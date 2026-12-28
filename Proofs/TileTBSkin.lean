import TileTBData

/-! Exterior and lateral triangles of TB in the order of the template. -/
namespace PolyHex.TileCert.TB
open Set Cubical Prescribed
open Turns (Point)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def rim : List (List Point) :=
  [[p0,p2,p3],
   [p1,p2,p3],
   [p0,p1,p5],
   [p1,p2,p6],
   [p2,p0,p7],
   [p0,p5,p4],
   [p0,p4,p7],
   [p1,p6,p5],
   [p2,p7,p6],
   [p0,p1,p9],
   [p1,p3,p10],
   [p3,p0,p11],
   [p0,p9,p8],
   [p0,p8,p11],
   [p1,p10,p9],
   [p3,p11,p10]]

def sides : List (List Point) :=
  [[p4,p5,p13],
   [p4,p13,p12],
   [p6,p5,p13],
   [p6,p13,p14],
   [p6,p7,p15],
   [p6,p15,p14],
   [p4,p7,p15],
   [p4,p15,p12],
   [p8,p9,p13],
   [p8,p13,p12],
   [p10,p9,p13],
   [p10,p13,p14],
   [p10,p11,p15],
   [p10,p15,p14],
   [p8,p11,p15],
   [p8,p15,p12]]

def skin : List (List Point) := rim ++ sides

end PolyHex.TileCert.TB
