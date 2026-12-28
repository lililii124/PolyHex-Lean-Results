"""Build in an empty directory, then replay the project with external libraries only."""
import argparse
import csv
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
RECORD = ROOT / "audit"
BASE_MANIFEST = "2d3f8ed7ed4683532b4c2cbabb748a94cb0e9555785a400de83443475f3a2924"
TOPP = {
    "CheckScope": "lean/CheckScope.lean",
    "FaceDuality": "lean/FaceDuality.lean",
    "ToppOwners": "core/formal/ToppOwners.lean",
    "ToppFlat": "core/formal/ToppFlat.lean",
    "ToppTarget": "core/formal/ToppTarget.lean",
    "EvenBoundary": "lean/EvenBoundary.lean",
    "PanelAlgebra": "lean/PanelAlgebra.lean",
    "ToppPath": "core/formal/ToppPath.lean",
    "ToppRim": "core/formal/ToppRim.lean",
    "ToppPrimal": "core/formal/ToppPrimal.lean",
    "ToppPoint": "core/formal/ToppPoint.lean",
    "ToppTrace": "core/formal/ToppTrace.lean",
    "TetPotential": "lean/TetPotential.lean",
    "ToppHalf": "core/formal/ToppHalf.lean",
    "IncidentCells": "lean/IncidentCells.lean",
    "ToppChart": "core/formal/ToppChart.lean",
    "ToppDual": "core/formal/ToppDual.lean",
    "InsideFaces": "lean/InsideFaces.lean",
    "FaceSums": "lean/FaceSums.lean",
    "PanelCycle": "lean/PanelCycle.lean",
    "CloseTrace": "lean/CloseTrace.lean",
    "TOPP27": "lean/TOPP27.lean",
    "TOPP27Geometry": "lean/TOPP27Geometry.lean"
}
EXTERNAL = {
    "HallFinite": ("Combinatorics/Hall/Finite.lean",
                   "2a52f3ea6e52d30a491348ab124612d480b8b83c24f2c11f15ffe82848a00696"),
    "RadonFinite": ("Analysis/Convex/Radon.lean",
                    "95ede36a433ea842cdf5f7eec99c2995517b53f55d3c4d027f39f70617751795"),
    "GaugeRescale": ("Analysis/Convex/GaugeRescale.lean",
                     "a29ba83a44df7b727bfbc0823ea702625fbf052f6302c95eb1c93c7523d6d640"),
}
ALLOWED = {"Classical.choice", "Quot.sound", "propext"}


def require(test, message):
    if not test:
        raise ValueError(str(message))


def digest(path):
    with path.open("rb") as stream:
        h = sha256()
        while block := stream.read(131072):
            h.update(block)
        return h.hexdigest()


def read_json(name):
    return json.loads((RECORD / name).read_bytes())


def check_trace(path, order):
    names = [line.split()[0] for line in path.read_text("utf8").splitlines()]
    require(names == order, f"Incomplete replay trace in {path}")


def check_sources(base, math, topp):
    manifest = base / "SHA256SUMS"
    require(digest(manifest) == BASE_MANIFEST, "Wrong upstream source manifest")
    for line in manifest.read_text("utf8").splitlines():
        expected, f = line.split("  ", 1)
        require(digest(base / f) == expected, f)
    order = (RECORD / "modules.txt").read_text("utf8").splitlines()
    stats = read_json("results.json")
    hashes = read_json("sources.json")
    require(len(order) == len(set(order)) == stats["Project modules"], "Module count")
    require(set(order) == set(hashes) == set(read_json("objects.json")), "Module sets")
    require(order[-1] == "CheckOpenProblems", "Missing final client")
    check_trace(RECORD / "trace.log", order)
    require(digest(ROOT / "OpenReplay.lean") == stats["runner_sha256"], "Replay program")
    sources = {n: base / "formal" / (n + ".lean") for n in order[:519]}
    sources.update({n: topp / path for n, path in TOPP.items()})
    for f in [*(ROOT / "Proofs").glob("*.lean"), *(ROOT / "Spec").glob("*.lean"),
              ROOT / "CheckOpenProblems.lean"]:
        require(f.stem not in sources, f"Duplicate module {f}")
        sources[f.stem] = f
    require(set(sources) == set(order), set(sources) ^ set(order))
    seen = set()
    for n in order:
        f = sources[n]
        require(digest(f) == hashes[n], f)
        imports = re.findall(r"^import\s+([\w.]+)", f.read_text("utf8"), re.M)
        require((set(imports) & set(order)) <= seen, f"Import order at {n}")
        seen.add(n)
    extra = {}
    for n, (path, expected) in EXTERNAL.items():
        f = math / "Mathlib" / path
        raw = f.read_bytes().replace(b"\r\n", b"\n")
        require(sha256(raw).hexdigest() == expected, f)
        extra[n] = f
    with (RECORD / "entries.tsv").open(encoding="utf8", newline="") as stream:
        entries = list(csv.DictReader(stream, delimiter="\t"))
    client = sources["CheckOpenProblems"].read_text("utf8")
    checks = re.findall(r"^#print axioms (\S+)", client, re.M)
    require(len(entries) == len(checks) == len(set(checks)) == stats["checked_entries"],
            "Named check count")
    for name, row in zip(checks, entries):
        target = name if name.startswith("PolyHex.") else "PolyHex.Prescribed.Unnumbered." + name
        require(row["declaration"] == target and row["module"] in seen, name)
        require(set(filter(None, row["axioms"].split(", "))) <= ALLOWED, name)
    print(f"Verified {len(order)} module sources and {len(entries)} named check records.")
    return order, sources, extra, entries, stats


def check_results(client, replay, trace, order, entries, stats):
    check_trace(trace, order)
    k = replay.read_text("utf8")
    require("Kernel replay passed" in k.splitlines(), "Kernel did not pass")
    require("Axioms [Classical.choice, Quot.sound, propext]" in k.splitlines(), "Axiom set")
    for key in ["Project modules", "Distinct project declarations", "Theorem declarations",
                "Closure roots", "Transitive dependencies including roots"]:
        require(f"{key} {stats[key]}" in k.splitlines(), key)
    owners = {name: mod for mod, name in re.findall(r"^Local (\S+) (.+)$", k, re.M)}
    found = {}
    report = re.compile(r"^'(.+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])$", re.M)
    for m in report.finditer(client.read_text("utf8")):
        require(m[1] not in found, m[1])
        found[m[1]] = sorted(a.strip() for a in (m[2] or "").split(",") if a.strip())
    require(len(found) == len(entries), "Client output count")
    for row in entries:
        name = row["declaration"]
        require(owners.get(name) == row["module"], name)
        require(", ".join(found[name]) == row["axioms"] and set(found[name]) <= ALLOWED, name)
    print("Kernel, replay trace, declaration ownership, and client axioms verified.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", type=Path, required=True)
    parser.add_argument("--mathlib", type=Path, required=True)
    parser.add_argument("--topp", type=Path, required=True, help="Upstream TOPP supplement directory")
    parser.add_argument("--out", type=Path)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--check-only", action="store_true",
                        help="Check source hashes, module order and saved records without running Lean")
    args = parser.parse_args()
    base, math = args.base.resolve(), args.mathlib.resolve()
    order, sources, extra, entries, stats = check_sources(base, math, args.topp.resolve())
    sys.path.insert(0, str(base / "formal"))
    import audit
    libs = audit.mathlib_paths(math)
    modules = audit.discover()
    require(set(modules) == set(order[:519]), "Base module inventory")
    saved = json.loads((base / "formal/audit-report.json").read_bytes())
    expected = {r["name"]: r["declarations"] for r in saved["modules"]}
    require(saved["ok"] and saved["mode"] == "full" and not saved["skipped"], "Base audit")
    if args.check_only:
        print("Source and record check only. No compilation or new kernel replay.")
        return
    require(args.out is not None, "Pass a new directory to --out")
    dest = args.out.resolve()
    require(not dest.exists(), f"Choose a fresh output path. {dest} already exists.")
    exe = shutil.which(args.lean)
    require(exe, "Lean executable unavailable")
    lean = os.path.abspath(exe)
    env = dict(os.environ, ELAN_TOOLCHAIN="leanprover/lean4:v4.14.0")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "POLYHEX_REPLAY_LOG"):
        env.pop(key, None)
    env["PATH"] = os.path.dirname(lean) + os.pathsep + env.get("PATH", "")
    version = subprocess.check_output([lean, "--short-version"], env=env, text=True).strip()
    require(version == audit.VERSION == saved["lean"] == "4.14.0", "Lean version")
    env["LEAN_SYSROOT"] = subprocess.check_output([lean, "--print-prefix"], env=env, text=True).strip()
    src, obj, ext, logs = [dest / n for n in ("src", "olean", "external", "logs")]
    dest.mkdir(parents=True)
    for d in (src, obj, ext, logs):
        d.mkdir()
    for name, file in sources.items():
        shutil.copyfile(file, src / (name + ".lean"))
    shutil.copyfile(ROOT / "OpenReplay.lean", dest / "OpenReplay.lean")
    (dest / "modules.txt").write_bytes(("\n".join(order) + "\n").encode())

    def run(name, cmd, cwd, paths, **updates):
        print(name, flush=True)
        process_env = dict(env, LEAN_PATH=os.pathsep.join(map(str, paths)), **updates)
        result = subprocess.run(cmd, cwd=cwd, env=process_env, capture_output=True)
        (logs / (name + ".log")).write_bytes(result.stdout + result.stderr)
        require(result.returncode == 0 and not result.stderr, f"See {logs / (name + '.log')}")
        return result

    for n in order[:519]:
        result = run(n, [lean, "-j1", "--json", "-DwarningAsError=true", "-o",
                         str(obj / (n + ".olean")), n + ".lean"], src, [obj, *libs])
        result.stdout = result.stdout.decode("utf8")
        result.stderr = result.stderr.decode("utf8")
        require(audit.check_report(modules[n], result) == expected[n], n)
    run("upstream", [sys.executable, "-B", "replay_targets.py", "--mathlib", str(math),
                     "--lean", lean, "-j", "1", "--olean", str(obj)], base, libs)
    for n, file in extra.items():
        shutil.copyfile(file, ext / (n + ".lean"))
        run(n, [lean, "-j1", "-o", n + ".olean", n + ".lean"], ext, libs)
    for n in order[519:]:
        run(n, [lean, "-j1", "-DwarningAsError=true", "-o", str(obj / (n + ".olean")),
                n + ".lean"], src, [obj, ext, *libs])
    hashes = {n: digest(obj / (n + ".olean")) for n in order}
    (dest / "objects.json").write_text(json.dumps(hashes, indent=2) + "\n", encoding="utf8")
    trace = dest / "trace.log"
    run("kernel", [lean, "-j1", "-DwarningAsError=true", "--run", "OpenReplay.lean",
                   str(obj), "modules.txt"], dest, [ext, *libs], POLYHEX_REPLAY_LOG=str(trace))
    for n in order:
        require(hashes[n] == digest(obj / (n + ".olean")), n)
    check_results(logs / "CheckOpenProblems.log", logs / "kernel.log", trace, order, entries, stats)


if __name__ == "__main__":
    main()
