import LocalWeights

namespace PolyHex.Prescribed.Unnumbered.LocalScheme
open Gluing.Counts Weights

def rulesTB : List Rule :=
  [(((2, 10),(14, 15)),false,true),
   (((2, 6),(14, 15)),false,true),
   (((0, 4),(12, 15)),false,true),
   (((2, 10),(3, 11)),false,true),
   (((0, 4),(12, 13)),true,false),
   (((0, 8),(12, 15)),false,true),
   (((0, 8),(12, 13)),false,false),
   (((0, 8),(9, 13)),false,true),
   (((2, 6),(7, 15)),true,false),
   (((0, 8),(11, 15)),true,false),
   (((1, 10),(13, 14)),true,false),
   (((2, 10),(11, 15)),true,false),
   (((1, 6),(13, 14)),false,true),
   (((1, 6),(5, 13)),false,true),
   (((0, 1),(5, 13)),true,true),
   (((0, 4),(5, 13)),true,false),
   (((0, 2),(3, 11)),true,true),
   (((0, 2),(11, 15)),false,false),
   (((0, 2),(7, 15)),false,true),
   (((0, 4),(7, 15)),true,false),
   (((0, 1),(9, 13)),true,false),
   (((1, 10),(9, 13)),true,false)]

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem legalTB : legal TB rulesTB = true := rfl

theorem coversTB : covers (TB.filterMap (balance (passageColor 3))) rulesTB = true := rfl

theorem solveTB {W : Type} (R : Arithmetic W) : Solvable R (passageColor 3) TB :=
  certify R rulesTB legalTB coversTB

end PolyHex.Prescribed.Unnumbered.LocalScheme
