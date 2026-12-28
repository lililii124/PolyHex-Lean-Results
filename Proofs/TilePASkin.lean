import TilePAData

/-! Exterior and lateral triangles of PA in the order of the template. -/
namespace PolyHex.TileCert.PA
open Set Cubical Prescribed
open Turns (Point)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def rim : List (List Point) :=
  [[p1,p2,p4],
   [p2,p3,p4],
   [p3,p0,p4],
   [p0,p1,p18],
   [p1,p4,p19],
   [p4,p0,p20],
   [p0,p18,p17],
   [p0,p17,p20],
   [p1,p19,p18],
   [p4,p20,p19]]

def sides : List (List Point) :=
  [[p0,p1,p22],
   [p0,p22,p21],
   [p2,p1,p22],
   [p2,p22,p23],
   [p2,p3,p24],
   [p2,p24,p23],
   [p0,p3,p24],
   [p0,p24,p21],
   [p5,p6,p22],
   [p5,p22,p21],
   [p7,p6,p22],
   [p7,p22,p23],
   [p7,p8,p24],
   [p7,p24,p23],
   [p5,p8,p24],
   [p5,p24,p21],
   [p5,p6,p26],
   [p5,p26,p25],
   [p7,p6,p26],
   [p7,p26,p27],
   [p7,p8,p28],
   [p7,p28,p27],
   [p5,p8,p28],
   [p5,p28,p25],
   [p9,p10,p26],
   [p9,p26,p25],
   [p11,p10,p26],
   [p11,p26,p27],
   [p11,p12,p28],
   [p11,p28,p27],
   [p9,p12,p28],
   [p9,p28,p25],
   [p9,p10,p30],
   [p9,p30,p29],
   [p11,p10,p30],
   [p11,p30,p31],
   [p11,p12,p32],
   [p11,p32,p31],
   [p9,p12,p32],
   [p9,p32,p29],
   [p13,p14,p30],
   [p13,p30,p29],
   [p15,p14,p30],
   [p15,p30,p31],
   [p15,p16,p32],
   [p15,p32,p31],
   [p13,p16,p32],
   [p13,p32,p29],
   [p13,p14,p34],
   [p13,p34,p33],
   [p15,p14,p34],
   [p15,p34,p35],
   [p15,p16,p36],
   [p15,p36,p35],
   [p13,p16,p36],
   [p13,p36,p33],
   [p17,p18,p34],
   [p17,p34,p33],
   [p19,p18,p34],
   [p19,p34,p35],
   [p19,p20,p36],
   [p19,p36,p35],
   [p17,p20,p36],
   [p17,p36,p33]]

def skin : List (List Point) := rim ++ sides

end PolyHex.TileCert.PA
