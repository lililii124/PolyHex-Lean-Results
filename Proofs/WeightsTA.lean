import LocalWeights

namespace PolyHex.Prescribed.Unnumbered.LocalScheme
open Gluing.Counts Weights

def rulesTA : List Rule :=
  [(((3, 10),(14, 15)),false,true),
   (((3, 6),(14, 15)),false,true),
   (((0, 4),(12, 15)),false,true),
   (((3, 6),(2, 7)),false,true),
   (((0, 4),(12, 13)),true,false),
   (((0, 8),(12, 15)),false,true),
   (((0, 8),(12, 13)),false,false),
   (((0, 8),(9, 13)),false,true),
   (((3, 6),(7, 15)),true,false),
   (((0, 8),(11, 15)),true,false),
   (((1, 10),(13, 14)),true,false),
   (((3, 10),(11, 15)),true,false),
   (((1, 6),(13, 14)),false,true),
   (((1, 6),(5, 13)),false,true),
   (((0, 1),(5, 13)),true,true),
   (((0, 4),(5, 13)),true,false),
   (((0, 3),(2, 7)),true,true),
   (((0, 3),(7, 15)),false,false),
   (((0, 3),(11, 15)),false,true),
   (((0, 4),(7, 15)),true,false),
   (((0, 1),(9, 13)),true,false),
   (((1, 10),(9, 13)),true,false)]

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem legalTA : legal TA rulesTA = true := rfl

theorem coversTA : covers (TA.filterMap (balance (passageColor 2))) rulesTA = true := rfl

theorem solveTA {W : Type} (R : Arithmetic W) : Solvable R (passageColor 2) TA :=
  certify R rulesTA legalTA coversTA

end PolyHex.Prescribed.Unnumbered.LocalScheme
