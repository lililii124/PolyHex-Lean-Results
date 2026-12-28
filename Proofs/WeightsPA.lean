import LocalWeights

namespace PolyHex.Prescribed.Unnumbered.LocalScheme
open Gluing.Counts Weights

def rulesPA : List Rule :=
  [(((4, 11),(22, 31)),true,true),
   (((4, 7),(22, 23)),false,true),
   (((4, 11),(22, 27)),false,false),
   (((4, 11),(27, 28)),false,true),
   (((0, 4),(16, 36)),true,true),
   (((4, 11),(12, 32)),false,false),
   (((4, 11),(31, 32)),false,true),
   (((4, 5),(25, 28)),false,true),
   (((4, 5),(21, 25)),false,true),
   (((0, 4),(16, 32)),false,true),
   (((0, 9),(22, 25)),false,true),
   (((0, 9),(22, 30)),false,true),
   (((0, 13),(14, 34)),false,false),
   (((0, 13),(33, 34)),false,true),
   (((4, 19),(1, 35)),true,true),
   (((4, 15),(1, 35)),true,true),
   (((4, 7),(22, 27)),true,true),
   (((4, 15),(1, 22)),false,false),
   (((4, 15),(22, 31)),false,false),
   (((4, 15),(31, 32)),false,true),
   (((4, 7),(27, 28)),false,false),
   (((4, 7),(8, 28)),false,true),
   (((4, 5),(8, 24)),false,true),
   (((4, 15),(35, 36)),false,false),
   (((4, 15),(16, 36)),false,true),
   (((0, 13),(16, 36)),false,true),
   (((0, 13),(16, 32)),false,false),
   (((0, 13),(29, 30)),false,true),
   (((0, 13),(29, 32)),false,true),
   (((4, 9),(12, 32)),false,true),
   (((4, 9),(12, 28)),false,false),
   (((4, 9),(25, 28)),false,true),
   (((4, 7),(23, 24)),true,false),
   (((0, 4),(21, 25)),false,true),
   (((0, 4),(21, 24)),false,false),
   (((0, 4),(3, 24)),false,true),
   (((4, 15),(16, 32)),true,false),
   (((4, 5),(21, 24)),true,false),
   (((4, 5),(8, 28)),true,false),
   (((0, 9),(29, 30)),true,false),
   (((0, 17),(33, 34)),false,true),
   (((0, 17),(33, 36)),false,false),
   (((0, 17),(20, 36)),false,true),
   (((0, 13),(14, 30)),true,false),
   (((0, 4),(20, 36)),false,true),
   (((0, 13),(33, 36)),true,false),
   (((4, 11),(12, 28)),true,false),
   (((2, 4),(1, 22)),true,true),
   (((4, 7),(8, 24)),true,false),
   (((0, 17),(18, 34)),true,false),
   (((2, 4),(22, 23)),false,false),
   (((2, 4),(23, 24)),false,false),
   (((2, 4),(3, 24)),false,true),
   (((0, 9),(29, 32)),true,false),
   (((4, 19),(35, 36)),false,false),
   (((4, 19),(20, 36)),false,true)]

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/- Keep the large table reductions independent, one per rule.
Both the elaborator and the independent kernel can release their caches
between these proofs. -/
private theorem certifyHead (r : Rule) (rs : List Rule)
    (ok : (PA.countP (incident (dst r)) == 2 && dst r != src r && clean (dst r) rs) = true)
    (tail : legal PA rs = true) : legal PA (r :: rs) = true := by
  rw [legal,ok,tail]
  rfl

private theorem passed56 : legal PA (rulesPA.drop 56) = true := rfl

private theorem passed55 : legal PA (rulesPA.drop 55) = true :=
  certifyHead (((4, 19),(20, 36)),false,true) (rulesPA.drop 56) rfl passed56

private theorem passed54 : legal PA (rulesPA.drop 54) = true :=
  certifyHead (((4, 19),(35, 36)),false,false) (rulesPA.drop 55) rfl passed55

private theorem passed53 : legal PA (rulesPA.drop 53) = true :=
  certifyHead (((0, 9),(29, 32)),true,false) (rulesPA.drop 54) rfl passed54

private theorem passed52 : legal PA (rulesPA.drop 52) = true :=
  certifyHead (((2, 4),(3, 24)),false,true) (rulesPA.drop 53) rfl passed53

private theorem passed51 : legal PA (rulesPA.drop 51) = true :=
  certifyHead (((2, 4),(23, 24)),false,false) (rulesPA.drop 52) rfl passed52

private theorem passed50 : legal PA (rulesPA.drop 50) = true :=
  certifyHead (((2, 4),(22, 23)),false,false) (rulesPA.drop 51) rfl passed51

private theorem passed49 : legal PA (rulesPA.drop 49) = true :=
  certifyHead (((0, 17),(18, 34)),true,false) (rulesPA.drop 50) rfl passed50

private theorem passed48 : legal PA (rulesPA.drop 48) = true :=
  certifyHead (((4, 7),(8, 24)),true,false) (rulesPA.drop 49) rfl passed49

private theorem passed47 : legal PA (rulesPA.drop 47) = true :=
  certifyHead (((2, 4),(1, 22)),true,true) (rulesPA.drop 48) rfl passed48

private theorem passed46 : legal PA (rulesPA.drop 46) = true :=
  certifyHead (((4, 11),(12, 28)),true,false) (rulesPA.drop 47) rfl passed47

private theorem passed45 : legal PA (rulesPA.drop 45) = true :=
  certifyHead (((0, 13),(33, 36)),true,false) (rulesPA.drop 46) rfl passed46

private theorem passed44 : legal PA (rulesPA.drop 44) = true :=
  certifyHead (((0, 4),(20, 36)),false,true) (rulesPA.drop 45) rfl passed45

private theorem passed43 : legal PA (rulesPA.drop 43) = true :=
  certifyHead (((0, 13),(14, 30)),true,false) (rulesPA.drop 44) rfl passed44

private theorem passed42 : legal PA (rulesPA.drop 42) = true :=
  certifyHead (((0, 17),(20, 36)),false,true) (rulesPA.drop 43) rfl passed43

private theorem passed41 : legal PA (rulesPA.drop 41) = true :=
  certifyHead (((0, 17),(33, 36)),false,false) (rulesPA.drop 42) rfl passed42

private theorem passed40 : legal PA (rulesPA.drop 40) = true :=
  certifyHead (((0, 17),(33, 34)),false,true) (rulesPA.drop 41) rfl passed41

private theorem passed39 : legal PA (rulesPA.drop 39) = true :=
  certifyHead (((0, 9),(29, 30)),true,false) (rulesPA.drop 40) rfl passed40

private theorem passed38 : legal PA (rulesPA.drop 38) = true :=
  certifyHead (((4, 5),(8, 28)),true,false) (rulesPA.drop 39) rfl passed39

private theorem passed37 : legal PA (rulesPA.drop 37) = true :=
  certifyHead (((4, 5),(21, 24)),true,false) (rulesPA.drop 38) rfl passed38

private theorem passed36 : legal PA (rulesPA.drop 36) = true :=
  certifyHead (((4, 15),(16, 32)),true,false) (rulesPA.drop 37) rfl passed37

private theorem passed35 : legal PA (rulesPA.drop 35) = true :=
  certifyHead (((0, 4),(3, 24)),false,true) (rulesPA.drop 36) rfl passed36

private theorem passed34 : legal PA (rulesPA.drop 34) = true :=
  certifyHead (((0, 4),(21, 24)),false,false) (rulesPA.drop 35) rfl passed35

private theorem passed33 : legal PA (rulesPA.drop 33) = true :=
  certifyHead (((0, 4),(21, 25)),false,true) (rulesPA.drop 34) rfl passed34

private theorem passed32 : legal PA (rulesPA.drop 32) = true :=
  certifyHead (((4, 7),(23, 24)),true,false) (rulesPA.drop 33) rfl passed33

private theorem passed31 : legal PA (rulesPA.drop 31) = true :=
  certifyHead (((4, 9),(25, 28)),false,true) (rulesPA.drop 32) rfl passed32

private theorem passed30 : legal PA (rulesPA.drop 30) = true :=
  certifyHead (((4, 9),(12, 28)),false,false) (rulesPA.drop 31) rfl passed31

private theorem passed29 : legal PA (rulesPA.drop 29) = true :=
  certifyHead (((4, 9),(12, 32)),false,true) (rulesPA.drop 30) rfl passed30

private theorem passed28 : legal PA (rulesPA.drop 28) = true :=
  certifyHead (((0, 13),(29, 32)),false,true) (rulesPA.drop 29) rfl passed29

private theorem passed27 : legal PA (rulesPA.drop 27) = true :=
  certifyHead (((0, 13),(29, 30)),false,true) (rulesPA.drop 28) rfl passed28

private theorem passed26 : legal PA (rulesPA.drop 26) = true :=
  certifyHead (((0, 13),(16, 32)),false,false) (rulesPA.drop 27) rfl passed27

private theorem passed25 : legal PA (rulesPA.drop 25) = true :=
  certifyHead (((0, 13),(16, 36)),false,true) (rulesPA.drop 26) rfl passed26

private theorem passed24 : legal PA (rulesPA.drop 24) = true :=
  certifyHead (((4, 15),(16, 36)),false,true) (rulesPA.drop 25) rfl passed25

private theorem passed23 : legal PA (rulesPA.drop 23) = true :=
  certifyHead (((4, 15),(35, 36)),false,false) (rulesPA.drop 24) rfl passed24

private theorem passed22 : legal PA (rulesPA.drop 22) = true :=
  certifyHead (((4, 5),(8, 24)),false,true) (rulesPA.drop 23) rfl passed23

private theorem passed21 : legal PA (rulesPA.drop 21) = true :=
  certifyHead (((4, 7),(8, 28)),false,true) (rulesPA.drop 22) rfl passed22

private theorem passed20 : legal PA (rulesPA.drop 20) = true :=
  certifyHead (((4, 7),(27, 28)),false,false) (rulesPA.drop 21) rfl passed21

private theorem passed19 : legal PA (rulesPA.drop 19) = true :=
  certifyHead (((4, 15),(31, 32)),false,true) (rulesPA.drop 20) rfl passed20

private theorem passed18 : legal PA (rulesPA.drop 18) = true :=
  certifyHead (((4, 15),(22, 31)),false,false) (rulesPA.drop 19) rfl passed19

private theorem passed17 : legal PA (rulesPA.drop 17) = true :=
  certifyHead (((4, 15),(1, 22)),false,false) (rulesPA.drop 18) rfl passed18

private theorem passed16 : legal PA (rulesPA.drop 16) = true :=
  certifyHead (((4, 7),(22, 27)),true,true) (rulesPA.drop 17) rfl passed17

private theorem passed15 : legal PA (rulesPA.drop 15) = true :=
  certifyHead (((4, 15),(1, 35)),true,true) (rulesPA.drop 16) rfl passed16

private theorem passed14 : legal PA (rulesPA.drop 14) = true :=
  certifyHead (((4, 19),(1, 35)),true,true) (rulesPA.drop 15) rfl passed15

private theorem passed13 : legal PA (rulesPA.drop 13) = true :=
  certifyHead (((0, 13),(33, 34)),false,true) (rulesPA.drop 14) rfl passed14

private theorem passed12 : legal PA (rulesPA.drop 12) = true :=
  certifyHead (((0, 13),(14, 34)),false,false) (rulesPA.drop 13) rfl passed13

private theorem passed11 : legal PA (rulesPA.drop 11) = true :=
  certifyHead (((0, 9),(22, 30)),false,true) (rulesPA.drop 12) rfl passed12

private theorem passed10 : legal PA (rulesPA.drop 10) = true :=
  certifyHead (((0, 9),(22, 25)),false,true) (rulesPA.drop 11) rfl passed11

private theorem passed9 : legal PA (rulesPA.drop 9) = true :=
  certifyHead (((0, 4),(16, 32)),false,true) (rulesPA.drop 10) rfl passed10

private theorem passed8 : legal PA (rulesPA.drop 8) = true :=
  certifyHead (((4, 5),(21, 25)),false,true) (rulesPA.drop 9) rfl passed9

private theorem passed7 : legal PA (rulesPA.drop 7) = true :=
  certifyHead (((4, 5),(25, 28)),false,true) (rulesPA.drop 8) rfl passed8

private theorem passed6 : legal PA (rulesPA.drop 6) = true :=
  certifyHead (((4, 11),(31, 32)),false,true) (rulesPA.drop 7) rfl passed7

private theorem passed5 : legal PA (rulesPA.drop 5) = true :=
  certifyHead (((4, 11),(12, 32)),false,false) (rulesPA.drop 6) rfl passed6

private theorem passed4 : legal PA (rulesPA.drop 4) = true :=
  certifyHead (((0, 4),(16, 36)),true,true) (rulesPA.drop 5) rfl passed5

private theorem passed3 : legal PA (rulesPA.drop 3) = true :=
  certifyHead (((4, 11),(27, 28)),false,true) (rulesPA.drop 4) rfl passed4

private theorem passed2 : legal PA (rulesPA.drop 2) = true :=
  certifyHead (((4, 11),(22, 27)),false,false) (rulesPA.drop 3) rfl passed3

private theorem passed1 : legal PA (rulesPA.drop 1) = true :=
  certifyHead (((4, 7),(22, 23)),false,true) (rulesPA.drop 2) rfl passed2

private theorem passed0 : legal PA (rulesPA.drop 0) = true :=
  certifyHead (((4, 11),(22, 31)),true,true) (rulesPA.drop 1) rfl passed1

theorem legalPA : legal PA rulesPA = true := passed0

theorem coversPA : covers (PA.filterMap (balance pyramidColor)) rulesPA = true := rfl

theorem solvePA {W : Type} (R : Arithmetic W) : Solvable R pyramidColor PA :=
  certify R rulesPA legalPA coversPA

end PolyHex.Prescribed.Unnumbered.LocalScheme
