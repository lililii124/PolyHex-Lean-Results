# Reproduce the kernel check

Use Python 3.11 or later, Git, Lean 4.14.0 and the matching Mathlib release. Keep the checkouts in sibling directories. These shell commands assume that Git, Python, and elan are on the search path. Keep the files byte-for-byte identical on checkout.

```sh
git -c core.autocrlf=false clone https://github.com/lililii124/PolyHex-Lean-Results.git
git -c core.autocrlf=false clone --branch v1.2.0 https://github.com/lililii124/PolyHex-.git PolyHex-base
git -C PolyHex-base -c core.autocrlf=false worktree add --detach ../PolyHex-topp c07c27daaeaea42295f0750513aee43f4dd8599e
git -c core.autocrlf=false clone --depth 1 --branch v4.14.0 https://github.com/leanprover-community/mathlib4.git mathlib4
elan toolchain install leanprover/lean4:v4.14.0
cd mathlib4
lake exe cache get
cd ../PolyHex-Lean-Results
```

The [upstream revision](https://github.com/lililii124/PolyHex-/tree/8fe17ddfab4b0023354323992360499fb28b931d) is fixed by the digest of its source manifest. The runner verifies all files in that manifest and the project source hashes before compiling. The [simply connected meshing supplement](https://github.com/lililii124/PolyHex-/tree/c07c27daaeaea42295f0750513aee43f4dd8599e/supplements/topp27) contributes 23 modules. Their source files stay in the upstream repository. The driver copies those files into the same build as the other project modules and includes them in the kernel replay. To run only the inventory checks, use

```sh
python -B verify.py --base ../PolyHex-base --mathlib ../mathlib4 --topp ../PolyHex-topp/supplements/topp27 --check-only
```

For a clean build, choose a path that does not exist yet and run

```sh
python -B verify.py --base ../PolyHex-base --mathlib ../mathlib4 --topp ../PolyHex-topp/supplements/topp27 --out ../polyhex-build
```

The script uses one Lean worker at a time. It checks the upstream diagnostics against the pinned declaration report and runs the original target checks and replay. It compiles three unmodified Mathlib sources under the short module names used by the proofs. It then compiles the extension in [dependency order](audit/modules.txt) and runs [OpenReplay.lean](OpenReplay.lean). Only the external libraries are on the Lean search path during the final replay. The runner reads project objects as data.

The build directory contains sources, project objects, external support objects, per-module logs, a replay trace and object hashes. Verification compares the fresh trace with the full module order, checks declaration and dependency counts, and matches each client entry to its defining module and allowed axioms. Object hashes document one run and may depend on platform and paths.

The [archived results](audit/results.json) record an independent replay of a development build. That run reused previously compiled objects with matching source and object hashes. The complete client was compiled before replay. The portable driver in this repository was tested against the source inventory and saved client and kernel transcripts. A full run of this driver from a new checkout has not yet been recorded.
