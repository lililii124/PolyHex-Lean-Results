import TilePASkin
import TileBoundary

/-! Every boundary triangle of PA has a facet witness, in both directions. -/
namespace PolyHex.TileCert.PA
open Set Cubical Prescribed
open Turns (Point)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def patch73 : List (List Point) := [p17,p36,p33] :: []
private theorem edge73 : Exposed parent rest temp patch73 :=
  exposedInner (tri := [p17,p36,p33]) (D := []) t15 15 0
    t157 75 (by rfl) (by rfl) (by rfl) (by rfl) exposedNil
private def patch72 : List (List Point) := [p17,p20,p36] :: patch73
private theorem edge72 : Exposed parent rest temp patch72 :=
  exposedInner (tri := [p17,p20,p36]) (D := patch73) t13 13 1
    t156 74 (by rfl) (by rfl) (by rfl) (by rfl) edge73
private def patch71 : List (List Point) := [p19,p36,p35] :: patch72
private theorem edge71 : Exposed parent rest temp patch71 :=
  exposedInner (tri := [p19,p36,p35]) (D := patch72) t54 54 1
    t155 73 (by rfl) (by rfl) (by rfl) (by rfl) edge72
private def patch70 : List (List Point) := [p19,p20,p36] :: patch71
private theorem edge70 : Exposed parent rest temp patch70 :=
  exposedInner (tri := [p19,p20,p36]) (D := patch71) t53 53 0
    t154 72 (by rfl) (by rfl) (by rfl) (by rfl) edge71
private def patch69 : List (List Point) := [p19,p34,p35] :: patch70
private theorem edge69 : Exposed parent rest temp patch69 :=
  exposedInner (tri := [p19,p34,p35]) (D := patch70) t34 34 1
    t153 71 (by rfl) (by rfl) (by rfl) (by rfl) edge70
private def patch68 : List (List Point) := [p19,p18,p34] :: patch69
private theorem edge68 : Exposed parent rest temp patch68 :=
  exposedInner (tri := [p19,p18,p34]) (D := patch69) t33 33 0
    t152 70 (by rfl) (by rfl) (by rfl) (by rfl) edge69
private def patch67 : List (List Point) := [p17,p34,p33] :: patch68
private theorem edge67 : Exposed parent rest temp patch67 :=
  exposedInner (tri := [p17,p34,p33]) (D := patch68) t14 14 1
    t151 69 (by rfl) (by rfl) (by rfl) (by rfl) edge68
private def patch66 : List (List Point) := [p17,p18,p34] :: patch67
private theorem edge66 : Exposed parent rest temp patch66 :=
  exposedInner (tri := [p17,p18,p34]) (D := patch67) t12 12 0
    t150 68 (by rfl) (by rfl) (by rfl) (by rfl) edge67
private def patch65 : List (List Point) := [p13,p36,p33] :: patch66
private theorem edge65 : Exposed parent rest temp patch65 :=
  exposedInner (tri := [p13,p36,p33]) (D := patch66) t28 28 1
    t149 67 (by rfl) (by rfl) (by rfl) (by rfl) edge66
private def patch64 : List (List Point) := [p13,p16,p36] :: patch65
private theorem edge64 : Exposed parent rest temp patch64 :=
  exposedInner (tri := [p13,p16,p36]) (D := patch65) t24 24 0
    t148 66 (by rfl) (by rfl) (by rfl) (by rfl) edge65
private def patch63 : List (List Point) := [p15,p36,p35] :: patch64
private theorem edge63 : Exposed parent rest temp patch63 :=
  exposedInner (tri := [p15,p36,p35]) (D := patch64) t68 68 0
    t147 65 (by rfl) (by rfl) (by rfl) (by rfl) edge64
private def patch62 : List (List Point) := [p15,p16,p36] :: patch63
private theorem edge62 : Exposed parent rest temp patch62 :=
  exposedInner (tri := [p15,p16,p36]) (D := patch63) t66 66 1
    t146 64 (by rfl) (by rfl) (by rfl) (by rfl) edge63
private def patch61 : List (List Point) := [p15,p34,p35] :: patch62
private theorem edge61 : Exposed parent rest temp patch61 :=
  exposedInner (tri := [p15,p34,p35]) (D := patch62) t38 38 0
    t145 63 (by rfl) (by rfl) (by rfl) (by rfl) edge62
private def patch60 : List (List Point) := [p15,p14,p34] :: patch61
private theorem edge60 : Exposed parent rest temp patch60 :=
  exposedInner (tri := [p15,p14,p34]) (D := patch61) t37 37 1
    t144 62 (by rfl) (by rfl) (by rfl) (by rfl) edge61
private def patch59 : List (List Point) := [p13,p34,p33] :: patch60
private theorem edge59 : Exposed parent rest temp patch59 :=
  exposedInner (tri := [p13,p34,p33]) (D := patch60) t27 27 0
    t143 61 (by rfl) (by rfl) (by rfl) (by rfl) edge60
private def patch58 : List (List Point) := [p13,p14,p34] :: patch59
private theorem edge58 : Exposed parent rest temp patch58 :=
  exposedInner (tri := [p13,p14,p34]) (D := patch59) t22 22 1
    t142 60 (by rfl) (by rfl) (by rfl) (by rfl) edge59
private def patch57 : List (List Point) := [p13,p32,p29] :: patch58
private theorem edge57 : Exposed parent rest temp patch57 :=
  exposedInner (tri := [p13,p32,p29]) (D := patch58) t26 26 0
    t137 55 (by rfl) (by rfl) (by rfl) (by rfl) edge58
private def patch56 : List (List Point) := [p13,p16,p32] :: patch57
private theorem edge56 : Exposed parent rest temp patch56 :=
  exposedInner (tri := [p13,p16,p32]) (D := patch57) t23 23 1
    t136 54 (by rfl) (by rfl) (by rfl) (by rfl) edge57
private def patch55 : List (List Point) := [p15,p32,p31] :: patch56
private theorem edge55 : Exposed parent rest temp patch55 :=
  exposedInner (tri := [p15,p32,p31]) (D := patch56) t67 67 1
    t135 53 (by rfl) (by rfl) (by rfl) (by rfl) edge56
private def patch54 : List (List Point) := [p15,p16,p32] :: patch55
private theorem edge54 : Exposed parent rest temp patch54 :=
  exposedInner (tri := [p15,p16,p32]) (D := patch55) t65 65 0
    t134 52 (by rfl) (by rfl) (by rfl) (by rfl) edge55
private def patch53 : List (List Point) := [p15,p30,p31] :: patch54
private theorem edge53 : Exposed parent rest temp patch53 :=
  exposedInner (tri := [p15,p30,p31]) (D := patch54) t79 79 1
    t133 51 (by rfl) (by rfl) (by rfl) (by rfl) edge54
private def patch52 : List (List Point) := [p15,p14,p30] :: patch53
private theorem edge52 : Exposed parent rest temp patch52 :=
  exposedInner (tri := [p15,p14,p30]) (D := patch53) t36 36 0
    t132 50 (by rfl) (by rfl) (by rfl) (by rfl) edge53
private def patch51 : List (List Point) := [p13,p30,p29] :: patch52
private theorem edge51 : Exposed parent rest temp patch51 :=
  exposedInner (tri := [p13,p30,p29]) (D := patch52) t25 25 1
    t131 49 (by rfl) (by rfl) (by rfl) (by rfl) edge52
private def patch50 : List (List Point) := [p13,p14,p30] :: patch51
private theorem edge50 : Exposed parent rest temp patch50 :=
  exposedInner (tri := [p13,p14,p30]) (D := patch51) t21 21 0
    t130 48 (by rfl) (by rfl) (by rfl) (by rfl) edge51
private def patch49 : List (List Point) := [p9,p32,p29] :: patch50
private theorem edge49 : Exposed parent rest temp patch49 :=
  exposedInner (tri := [p9,p32,p29]) (D := patch50) t20 20 1
    t129 47 (by rfl) (by rfl) (by rfl) (by rfl) edge50
private def patch48 : List (List Point) := [p9,p12,p32] :: patch49
private theorem edge48 : Exposed parent rest temp patch48 :=
  exposedInner (tri := [p9,p12,p32]) (D := patch49) t59 59 0
    t128 46 (by rfl) (by rfl) (by rfl) (by rfl) edge49
private def patch47 : List (List Point) := [p11,p32,p31] :: patch48
private theorem edge47 : Exposed parent rest temp patch47 :=
  exposedInner (tri := [p11,p32,p31]) (D := patch48) t64 64 0
    t127 45 (by rfl) (by rfl) (by rfl) (by rfl) edge48
private def patch46 : List (List Point) := [p11,p12,p32] :: patch47
private theorem edge46 : Exposed parent rest temp patch46 :=
  exposedInner (tri := [p11,p12,p32]) (D := patch47) t62 62 1
    t126 44 (by rfl) (by rfl) (by rfl) (by rfl) edge47
private def patch45 : List (List Point) := [p11,p30,p31] :: patch46
private theorem edge45 : Exposed parent rest temp patch45 :=
  exposedInner (tri := [p11,p30,p31]) (D := patch46) t78 78 0
    t125 43 (by rfl) (by rfl) (by rfl) (by rfl) edge46
private def patch44 : List (List Point) := [p11,p10,p30] :: patch45
private theorem edge44 : Exposed parent rest temp patch44 :=
  exposedInner (tri := [p11,p10,p30]) (D := patch45) t81 81 2
    t124 42 (by rfl) (by rfl) (by rfl) (by rfl) edge45
private def patch43 : List (List Point) := [p9,p30,p29] :: patch44
private theorem edge43 : Exposed parent rest temp patch43 :=
  exposedInner (tri := [p9,p30,p29]) (D := patch44) t19 19 0
    t123 41 (by rfl) (by rfl) (by rfl) (by rfl) edge44
private def patch42 : List (List Point) := [p9,p10,p30] :: patch43
private theorem edge42 : Exposed parent rest temp patch42 :=
  exposedInner (tri := [p9,p10,p30]) (D := patch43) t80 80 2
    t122 40 (by rfl) (by rfl) (by rfl) (by rfl) edge43
private def patch41 : List (List Point) := [p9,p28,p25] :: patch42
private theorem edge41 : Exposed parent rest temp patch41 :=
  exposedInner (tri := [p9,p28,p25]) (D := patch42) t60 60 0
    t117 35 (by rfl) (by rfl) (by rfl) (by rfl) edge42
private def patch40 : List (List Point) := [p9,p12,p28] :: patch41
private theorem edge40 : Exposed parent rest temp patch40 :=
  exposedInner (tri := [p9,p12,p28]) (D := patch41) t58 58 1
    t116 34 (by rfl) (by rfl) (by rfl) (by rfl) edge41
private def patch39 : List (List Point) := [p11,p28,p27] :: patch40
private theorem edge39 : Exposed parent rest temp patch39 :=
  exposedInner (tri := [p11,p28,p27]) (D := patch40) t63 63 1
    t115 33 (by rfl) (by rfl) (by rfl) (by rfl) edge40
private def patch38 : List (List Point) := [p11,p12,p28] :: patch39
private theorem edge38 : Exposed parent rest temp patch38 :=
  exposedInner (tri := [p11,p12,p28]) (D := patch39) t61 61 0
    t114 32 (by rfl) (by rfl) (by rfl) (by rfl) edge39
private def patch37 : List (List Point) := [p11,p26,p27] :: patch38
private theorem edge37 : Exposed parent rest temp patch37 :=
  exposedInner (tri := [p11,p26,p27]) (D := patch38) t76 76 1
    t113 31 (by rfl) (by rfl) (by rfl) (by rfl) edge38
private def patch36 : List (List Point) := [p11,p10,p26] :: patch37
private theorem edge36 : Exposed parent rest temp patch36 :=
  exposedInner (tri := [p11,p10,p26]) (D := patch37) t81 81 3
    t112 30 (by rfl) (by rfl) (by rfl) (by rfl) edge37
private def patch35 : List (List Point) := [p9,p26,p25] :: patch36
private theorem edge35 : Exposed parent rest temp patch35 :=
  exposedInner (tri := [p9,p26,p25]) (D := patch36) t74 74 1
    t111 29 (by rfl) (by rfl) (by rfl) (by rfl) edge36
private def patch34 : List (List Point) := [p9,p10,p26] :: patch35
private theorem edge34 : Exposed parent rest temp patch34 :=
  exposedInner (tri := [p9,p10,p26]) (D := patch35) t80 80 3
    t110 28 (by rfl) (by rfl) (by rfl) (by rfl) edge35
private def patch33 : List (List Point) := [p5,p28,p25] :: patch34
private theorem edge33 : Exposed parent rest temp patch33 :=
  exposedInner (tri := [p5,p28,p25]) (D := patch34) t46 46 1
    t109 27 (by rfl) (by rfl) (by rfl) (by rfl) edge34
private def patch32 : List (List Point) := [p5,p8,p28] :: patch33
private theorem edge32 : Exposed parent rest temp patch32 :=
  exposedInner (tri := [p5,p8,p28]) (D := patch33) t43 43 0
    t108 26 (by rfl) (by rfl) (by rfl) (by rfl) edge33
private def patch31 : List (List Point) := [p7,p28,p27] :: patch32
private theorem edge31 : Exposed parent rest temp patch31 :=
  exposedInner (tri := [p7,p28,p27]) (D := patch32) t52 52 0
    t107 25 (by rfl) (by rfl) (by rfl) (by rfl) edge32
private def patch30 : List (List Point) := [p7,p8,p28] :: patch31
private theorem edge30 : Exposed parent rest temp patch30 :=
  exposedInner (tri := [p7,p8,p28]) (D := patch31) t48 48 1
    t106 24 (by rfl) (by rfl) (by rfl) (by rfl) edge31
private def patch29 : List (List Point) := [p7,p26,p27] :: patch30
private theorem edge29 : Exposed parent rest temp patch29 :=
  exposedInner (tri := [p7,p26,p27]) (D := patch30) t73 73 0
    t105 23 (by rfl) (by rfl) (by rfl) (by rfl) edge30
private def patch28 : List (List Point) := [p7,p6,p26] :: patch29
private theorem edge28 : Exposed parent rest temp patch28 :=
  exposedInner (tri := [p7,p6,p26]) (D := patch29) t72 72 2
    t104 22 (by rfl) (by rfl) (by rfl) (by rfl) edge29
private def patch27 : List (List Point) := [p5,p26,p25] :: patch28
private theorem edge27 : Exposed parent rest temp patch27 :=
  exposedInner (tri := [p5,p26,p25]) (D := patch28) t71 71 0
    t103 21 (by rfl) (by rfl) (by rfl) (by rfl) edge28
private def patch26 : List (List Point) := [p5,p6,p26] :: patch27
private theorem edge26 : Exposed parent rest temp patch26 :=
  exposedInner (tri := [p5,p6,p26]) (D := patch27) t69 69 2
    t102 20 (by rfl) (by rfl) (by rfl) (by rfl) edge27
private def patch25 : List (List Point) := [p5,p24,p21] :: patch26
private theorem edge25 : Exposed parent rest temp patch25 :=
  exposedInner (tri := [p5,p24,p21]) (D := patch26) t44 44 0
    t97 15 (by rfl) (by rfl) (by rfl) (by rfl) edge26
private def patch24 : List (List Point) := [p5,p8,p24] :: patch25
private theorem edge24 : Exposed parent rest temp patch24 :=
  exposedInner (tri := [p5,p8,p24]) (D := patch25) t42 42 1
    t96 14 (by rfl) (by rfl) (by rfl) (by rfl) edge25
private def patch23 : List (List Point) := [p7,p24,p23] :: patch24
private theorem edge23 : Exposed parent rest temp patch23 :=
  exposedInner (tri := [p7,p24,p23]) (D := patch24) t51 51 1
    t95 13 (by rfl) (by rfl) (by rfl) (by rfl) edge24
private def patch22 : List (List Point) := [p7,p8,p24] :: patch23
private theorem edge22 : Exposed parent rest temp patch22 :=
  exposedInner (tri := [p7,p8,p24]) (D := patch23) t47 47 0
    t94 12 (by rfl) (by rfl) (by rfl) (by rfl) edge23
private def patch21 : List (List Point) := [p7,p22,p23] :: patch22
private theorem edge21 : Exposed parent rest temp patch21 :=
  exposedInner (tri := [p7,p22,p23]) (D := patch22) t49 49 1
    t93 11 (by rfl) (by rfl) (by rfl) (by rfl) edge22
private def patch20 : List (List Point) := [p7,p6,p22] :: patch21
private theorem edge20 : Exposed parent rest temp patch20 :=
  exposedInner (tri := [p7,p6,p22]) (D := patch21) t72 72 3
    t92 10 (by rfl) (by rfl) (by rfl) (by rfl) edge21
private def patch19 : List (List Point) := [p5,p22,p21] :: patch20
private theorem edge19 : Exposed parent rest temp patch19 :=
  exposedInner (tri := [p5,p22,p21]) (D := patch20) t70 70 3
    t91 9 (by rfl) (by rfl) (by rfl) (by rfl) edge20
private def patch18 : List (List Point) := [p5,p6,p22] :: patch19
private theorem edge18 : Exposed parent rest temp patch18 :=
  exposedInner (tri := [p5,p6,p22]) (D := patch19) t69 69 3
    t90 8 (by rfl) (by rfl) (by rfl) (by rfl) edge19
private def patch17 : List (List Point) := [p0,p24,p21] :: patch18
private theorem edge17 : Exposed parent rest temp patch17 :=
  exposedInner (tri := [p0,p24,p21]) (D := patch18) t6 6 1
    t89 7 (by rfl) (by rfl) (by rfl) (by rfl) edge18
private def patch16 : List (List Point) := [p0,p3,p24] :: patch17
private theorem edge16 : Exposed parent rest temp patch16 :=
  exposedInner (tri := [p0,p3,p24]) (D := patch17) t4 4 2
    t88 6 (by rfl) (by rfl) (by rfl) (by rfl) edge17
private def patch15 : List (List Point) := [p2,p24,p23] :: patch16
private theorem edge15 : Exposed parent rest temp patch15 :=
  exposedInner (tri := [p2,p24,p23]) (D := patch16) t41 41 0
    t87 5 (by rfl) (by rfl) (by rfl) (by rfl) edge16
private def patch14 : List (List Point) := [p2,p3,p24] :: patch15
private theorem edge14 : Exposed parent rest temp patch14 :=
  exposedInner (tri := [p2,p3,p24]) (D := patch15) t39 39 2
    t86 4 (by rfl) (by rfl) (by rfl) (by rfl) edge15
private def patch13 : List (List Point) := [p2,p22,p23] :: patch14
private theorem edge13 : Exposed parent rest temp patch13 :=
  exposedInner (tri := [p2,p22,p23]) (D := patch14) t40 40 0
    t85 3 (by rfl) (by rfl) (by rfl) (by rfl) edge14
private def patch12 : List (List Point) := [p2,p1,p22] :: patch13
private theorem edge12 : Exposed parent rest temp patch12 :=
  exposedInner (tri := [p2,p1,p22]) (D := patch13) t29 29 2
    t84 2 (by rfl) (by rfl) (by rfl) (by rfl) edge13
private def patch11 : List (List Point) := [p0,p22,p21] :: patch12
private theorem edge11 : Exposed parent rest temp patch11 :=
  exposedInner (tri := [p0,p22,p21]) (D := patch12) t16 16 3
    t83 1 (by rfl) (by rfl) (by rfl) (by rfl) edge12
private def patch10 : List (List Point) := [p0,p1,p22] :: patch11
private theorem edge10 : Exposed parent rest temp patch10 :=
  exposedInner (tri := [p0,p1,p22]) (D := patch11) t1 1 3
    t82 0 (by rfl) (by rfl) (by rfl) (by rfl) edge11
private def patch9 : List (List Point) := [p4,p20,p19] :: patch10
private theorem edge9 : Exposed parent rest temp patch9 :=
  exposedOuter (tri := [p4,p20,p19]) (D := patch10) t53 53 3
    ⟨⟨0,1,-1⟩,-45864⟩ (by rfl) (by rfl) (by rfl) edge10
private def patch8 : List (List Point) := [p1,p19,p18] :: patch9
private theorem edge8 : Exposed parent rest temp patch8 :=
  exposedOuter (tri := [p1,p19,p18]) (D := patch9) t33 33 3
    ⟨⟨0,1,-1⟩,-45864⟩ (by rfl) (by rfl) (by rfl) edge9
private def patch7 : List (List Point) := [p0,p17,p20] :: patch8
private theorem edge7 : Exposed parent rest temp patch7 :=
  exposedOuter (tri := [p0,p17,p20]) (D := patch8) t13 13 3
    ⟨⟨0,1,-1⟩,-45864⟩ (by rfl) (by rfl) (by rfl) edge8
private def patch6 : List (List Point) := [p0,p18,p17] :: patch7
private theorem edge6 : Exposed parent rest temp patch6 :=
  exposedOuter (tri := [p0,p18,p17]) (D := patch7) t12 12 3
    ⟨⟨0,1,-1⟩,-45864⟩ (by rfl) (by rfl) (by rfl) edge7
private def patch5 : List (List Point) := [p4,p0,p20] :: patch6
private theorem edge5 : Exposed parent rest temp patch5 :=
  exposedOuter (tri := [p4,p0,p20]) (D := patch6) t5 5 3
    ⟨⟨0,1,-1⟩,-45864⟩ (by rfl) (by rfl) (by rfl) edge6
private def patch4 : List (List Point) := [p1,p4,p19] :: patch5
private theorem edge4 : Exposed parent rest temp patch4 :=
  exposedOuter (tri := [p1,p4,p19]) (D := patch5) t30 30 3
    ⟨⟨0,1,-1⟩,-45864⟩ (by rfl) (by rfl) (by rfl) edge5
private def patch3 : List (List Point) := [p0,p1,p18] :: patch4
private theorem edge3 : Exposed parent rest temp patch3 :=
  exposedOuter (tri := [p0,p1,p18]) (D := patch4) t0 0 3
    ⟨⟨0,1,-1⟩,-45864⟩ (by rfl) (by rfl) (by rfl) edge4
private def patch2 : List (List Point) := [p3,p0,p4] :: patch3
private theorem edge2 : Exposed parent rest temp patch2 :=
  exposedOuter (tri := [p3,p0,p4]) (D := patch3) t4 4 3
    ⟨⟨1,0,-1⟩,-45864⟩ (by rfl) (by rfl) (by rfl) edge3
private def patch1 : List (List Point) := [p2,p3,p4] :: patch2
private theorem edge1 : Exposed parent rest temp patch1 :=
  exposedOuter (tri := [p2,p3,p4]) (D := patch2) t39 39 3
    ⟨⟨0,-1,-1⟩,-45864⟩ (by rfl) (by rfl) (by rfl) edge2
private def patch0 : List (List Point) := [p1,p2,p4] :: patch1
private theorem edge0 : Exposed parent rest temp patch0 :=
  exposedOuter (tri := [p1,p2,p4]) (D := patch1) t29 29 3
    ⟨⟨-1,0,-1⟩,-45864⟩ (by rfl) (by rfl) (by rfl) edge1

theorem exposed : Exposed parent rest temp skin := edge0

private def keep81 : List Block := t81 :: []
private theorem check81 : Linked rest skin keep81 :=
  linkCons (a := t81) (xs := []) ![(false,80),(false,77),(true,44),(true,36)] (by rfl) linkNil
private def keep80 : List Block := t80 :: keep81
private theorem check80 : Linked rest skin keep80 :=
  linkCons (a := t80) (xs := keep81) ![(false,75),(false,81),(true,42),(true,34)] (by rfl) check81
private def keep79 : List Block := t79 :: keep80
private theorem check79 : Linked rest skin keep79 :=
  linkCons (a := t79) (xs := keep80) ![(false,78),(true,53),(false,57),(false,35)] (by rfl) check80
private def keep78 : List Block := t78 :: keep79
private theorem check78 : Linked rest skin keep78 :=
  linkCons (a := t78) (xs := keep79) ![(true,45),(false,79),(false,56),(false,77)] (by rfl) check79
private def keep77 : List Block := t77 :: keep78
private theorem check77 : Linked rest skin keep77 :=
  linkCons (a := t77) (xs := keep78) ![(false,81),(false,75),(false,78),(false,76)] (by rfl) check78
private def keep76 : List Block := t76 :: keep77
private theorem check76 : Linked rest skin keep76 :=
  linkCons (a := t76) (xs := keep77) ![(false,73),(true,37),(false,55),(false,77)] (by rfl) check77
private def keep75 : List Block := t75 :: keep76
private theorem check75 : Linked rest skin keep75 :=
  linkCons (a := t75) (xs := keep76) ![(false,77),(false,80),(false,18),(false,74)] (by rfl) check76
private def keep74 : List Block := t74 :: keep75
private theorem check74 : Linked rest skin keep74 :=
  linkCons (a := t74) (xs := keep75) ![(false,71),(true,35),(false,75),(false,17)] (by rfl) check75
private def keep73 : List Block := t73 :: keep74
private theorem check73 : Linked rest skin keep73 :=
  linkCons (a := t73) (xs := keep74) ![(true,29),(false,76),(false,50),(false,72)] (by rfl) check74
private def keep72 : List Block := t72 :: keep73
private theorem check72 : Linked rest skin keep72 :=
  linkCons (a := t72) (xs := keep73) ![(false,69),(false,73),(true,28),(true,20)] (by rfl) check73
private def keep71 : List Block := t71 :: keep72
private theorem check71 : Linked rest skin keep71 :=
  linkCons (a := t71) (xs := keep72) ![(true,27),(false,74),(false,69),(false,70)] (by rfl) check72
private def keep70 : List Block := t70 :: keep71
private theorem check70 : Linked rest skin keep70 :=
  linkCons (a := t70) (xs := keep71) ![(false,16),(false,71),(false,45),(true,19)] (by rfl) check71
private def keep69 : List Block := t69 :: keep70
private theorem check69 : Linked rest skin keep69 :=
  linkCons (a := t69) (xs := keep70) ![(false,71),(false,72),(true,26),(true,18)] (by rfl) check70
private def keep68 : List Block := t68 :: keep69
private theorem check68 : Linked rest skin keep68 :=
  linkCons (a := t68) (xs := keep69) ![(true,63),(false,54),(false,66),(false,32)] (by rfl) check69
private def keep67 : List Block := t67 :: keep68
private theorem check67 : Linked rest skin keep67 :=
  linkCons (a := t67) (xs := keep68) ![(false,64),(true,55),(false,65),(false,57)] (by rfl) check68
private def keep66 : List Block := t66 :: keep67
private theorem check66 : Linked rest skin keep66 :=
  linkCons (a := t66) (xs := keep67) ![(false,11),(true,62),(false,68),(false,65)] (by rfl) check67
private def keep65 : List Block := t65 :: keep66
private theorem check65 : Linked rest skin keep65 :=
  linkCons (a := t65) (xs := keep66) ![(true,54),(false,10),(false,67),(false,66)] (by rfl) check66
private def keep64 : List Block := t64 :: keep65
private theorem check64 : Linked rest skin keep64 :=
  linkCons (a := t64) (xs := keep65) ![(true,47),(false,67),(false,62),(false,56)] (by rfl) check65
private def keep63 : List Block := t63 :: keep64
private theorem check63 : Linked rest skin keep63 :=
  linkCons (a := t63) (xs := keep64) ![(false,52),(true,39),(false,61),(false,55)] (by rfl) check64
private def keep62 : List Block := t62 :: keep63
private theorem check62 : Linked rest skin keep62 :=
  linkCons (a := t62) (xs := keep63) ![(false,59),(true,46),(false,64),(false,61)] (by rfl) check63
private def keep61 : List Block := t61 :: keep62
private theorem check61 : Linked rest skin keep61 :=
  linkCons (a := t61) (xs := keep62) ![(true,38),(false,58),(false,63),(false,62)] (by rfl) check62
private def keep60 : List Block := t60 :: keep61
private theorem check60 : Linked rest skin keep60 :=
  linkCons (a := t60) (xs := keep61) ![(true,41),(false,46),(false,58),(false,8)] (by rfl) check61
private def keep59 : List Block := t59 :: keep60
private theorem check59 : Linked rest skin keep59 :=
  linkCons (a := t59) (xs := keep60) ![(true,48),(false,62),(false,9),(false,58)] (by rfl) check60
private def keep58 : List Block := t58 :: keep59
private theorem check58 : Linked rest skin keep58 :=
  linkCons (a := t58) (xs := keep59) ![(false,61),(true,40),(false,60),(false,59)] (by rfl) check59
private def keep57 : List Block := t57 :: keep58
private theorem check57 : Linked rest skin keep57 :=
  linkCons (a := t57) (xs := keep58) ![(false,79),(false,67),(false,56),(false,31)] (by rfl) check58
private def keep56 : List Block := t56 :: keep57
private theorem check56 : Linked rest skin keep56 :=
  linkCons (a := t56) (xs := keep57) ![(false,64),(false,78),(false,57),(false,55)] (by rfl) check57
private def keep55 : List Block := t55 :: keep56
private theorem check55 : Linked rest skin keep55 :=
  linkCons (a := t55) (xs := keep56) ![(false,76),(false,63),(false,50),(false,56)] (by rfl) check56
private def keep54 : List Block := t54 :: keep55
private theorem check54 : Linked rest skin keep54 :=
  linkCons (a := t54) (xs := keep55) ![(false,68),(true,71),(false,53),(false,30)] (by rfl) check55
private def keep53 : List Block := t53 :: keep54
private theorem check53 : Linked rest skin keep53 :=
  linkCons (a := t53) (xs := keep54) ![(true,70),(false,5),(false,54),(true,9)] (by rfl) check54
private def keep52 : List Block := t52 :: keep53
private theorem check52 : Linked rest skin keep52 :=
  linkCons (a := t52) (xs := keep53) ![(true,31),(false,63),(false,48),(false,50)] (by rfl) check53
private def keep51 : List Block := t51 :: keep52
private theorem check51 : Linked rest skin keep51 :=
  linkCons (a := t51) (xs := keep52) ![(false,41),(true,23),(false,47),(false,49)] (by rfl) check52
private def keep50 : List Block := t50 :: keep51
private theorem check50 : Linked rest skin keep50 :=
  linkCons (a := t50) (xs := keep51) ![(false,73),(false,55),(false,52),(false,49)] (by rfl) check51
private def keep49 : List Block := t49 :: keep50
private theorem check49 : Linked rest skin keep49 :=
  linkCons (a := t49) (xs := keep50) ![(false,40),(true,21),(false,51),(false,50)] (by rfl) check50
private def keep48 : List Block := t48 :: keep49
private theorem check48 : Linked rest skin keep48 :=
  linkCons (a := t48) (xs := keep49) ![(false,43),(true,30),(false,52),(false,47)] (by rfl) check49
private def keep47 : List Block := t47 :: keep48
private theorem check47 : Linked rest skin keep47 :=
  linkCons (a := t47) (xs := keep48) ![(true,22),(false,42),(false,51),(false,48)] (by rfl) check48
private def keep46 : List Block := t46 :: keep47
private theorem check46 : Linked rest skin keep46 :=
  linkCons (a := t46) (xs := keep47) ![(false,60),(true,33),(false,43),(false,45)] (by rfl) check47
private def keep45 : List Block := t45 :: keep46
private theorem check45 : Linked rest skin keep45 :=
  linkCons (a := t45) (xs := keep46) ![(false,7),(false,70),(false,46),(false,44)] (by rfl) check46
private def keep44 : List Block := t44 :: keep45
private theorem check44 : Linked rest skin keep44 :=
  linkCons (a := t44) (xs := keep45) ![(true,25),(false,6),(false,42),(false,45)] (by rfl) check45
private def keep43 : List Block := t43 :: keep44
private theorem check43 : Linked rest skin keep43 :=
  linkCons (a := t43) (xs := keep44) ![(true,32),(false,48),(false,46),(false,42)] (by rfl) check44
private def keep42 : List Block := t42 :: keep43
private theorem check42 : Linked rest skin keep42 :=
  linkCons (a := t42) (xs := keep43) ![(false,47),(true,24),(false,44),(false,43)] (by rfl) check43
private def keep41 : List Block := t41 :: keep42
private theorem check41 : Linked rest skin keep41 :=
  linkCons (a := t41) (xs := keep42) ![(true,15),(false,51),(false,39),(false,40)] (by rfl) check42
private def keep40 : List Block := t40 :: keep41
private theorem check40 : Linked rest skin keep40 :=
  linkCons (a := t40) (xs := keep41) ![(true,13),(false,49),(false,41),(false,29)] (by rfl) check41
private def keep39 : List Block := t39 :: keep40
private theorem check39 : Linked rest skin keep39 :=
  linkCons (a := t39) (xs := keep40) ![(false,41),(false,4),(true,14),(true,1)] (by rfl) check40
private def keep38 : List Block := t38 :: keep39
private theorem check38 : Linked rest skin keep38 :=
  linkCons (a := t38) (xs := keep39) ![(true,61),(false,34),(false,32),(false,37)] (by rfl) check39
private def keep37 : List Block := t37 :: keep38
private theorem check37 : Linked rest skin keep37 :=
  linkCons (a := t37) (xs := keep38) ![(false,38),(true,60),(false,3),(false,36)] (by rfl) check38
private def keep36 : List Block := t36 :: keep37
private theorem check36 : Linked rest skin keep36 :=
  linkCons (a := t36) (xs := keep37) ![(true,52),(false,35),(false,2),(false,37)] (by rfl) check37
private def keep35 : List Block := t35 :: keep36
private theorem check35 : Linked rest skin keep35 :=
  linkCons (a := t35) (xs := keep36) ![(false,36),(false,79),(false,1),(false,31)] (by rfl) check36
private def keep34 : List Block := t34 :: keep35
private theorem check34 : Linked rest skin keep34 :=
  linkCons (a := t34) (xs := keep35) ![(false,38),(true,69),(false,30),(false,33)] (by rfl) check35
private def keep33 : List Block := t33 :: keep34
private theorem check33 : Linked rest skin keep33 :=
  linkCons (a := t33) (xs := keep34) ![(true,68),(false,34),(false,0),(true,8)] (by rfl) check34
private def keep32 : List Block := t32 :: keep33
private theorem check32 : Linked rest skin keep32 :=
  linkCons (a := t32) (xs := keep33) ![(false,68),(false,38),(false,30),(false,31)] (by rfl) check33
private def keep31 : List Block := t31 :: keep32
private theorem check31 : Linked rest skin keep31 :=
  linkCons (a := t31) (xs := keep32) ![(false,57),(false,35),(false,32),(false,29)] (by rfl) check32
private def keep30 : List Block := t30 :: keep31
private theorem check30 : Linked rest skin keep30 :=
  linkCons (a := t30) (xs := keep31) ![(false,34),(false,54),(false,32),(true,4)] (by rfl) check31
private def keep29 : List Block := t29 :: keep30
private theorem check29 : Linked rest skin keep29 :=
  linkCons (a := t29) (xs := keep30) ![(false,31),(false,40),(true,12),(true,0)] (by rfl) check30
private def keep28 : List Block := t28 :: keep29
private theorem check28 : Linked rest skin keep28 :=
  linkCons (a := t28) (xs := keep29) ![(false,15),(true,65),(false,24),(false,27)] (by rfl) check29
private def keep27 : List Block := t27 :: keep28
private theorem check27 : Linked rest skin keep27 :=
  linkCons (a := t27) (xs := keep28) ![(true,59),(false,14),(false,22),(false,28)] (by rfl) check28
private def keep26 : List Block := t26 :: keep27
private theorem check26 : Linked rest skin keep26 :=
  linkCons (a := t26) (xs := keep27) ![(true,57),(false,20),(false,23),(false,25)] (by rfl) check27
private def keep25 : List Block := t25 :: keep26
private theorem check25 : Linked rest skin keep25 :=
  linkCons (a := t25) (xs := keep26) ![(false,19),(true,51),(false,21),(false,26)] (by rfl) check26
private def keep24 : List Block := t24 :: keep25
private theorem check24 : Linked rest skin keep24 :=
  linkCons (a := t24) (xs := keep25) ![(true,64),(false,11),(false,28),(false,23)] (by rfl) check25
private def keep23 : List Block := t23 :: keep24
private theorem check23 : Linked rest skin keep23 :=
  linkCons (a := t23) (xs := keep24) ![(false,10),(true,56),(false,26),(false,24)] (by rfl) check24
private def keep22 : List Block := t22 :: keep23
private theorem check22 : Linked rest skin keep22 :=
  linkCons (a := t22) (xs := keep23) ![(false,3),(true,58),(false,27),(false,21)] (by rfl) check23
private def keep21 : List Block := t21 :: keep22
private theorem check21 : Linked rest skin keep21 :=
  linkCons (a := t21) (xs := keep22) ![(true,50),(false,2),(false,25),(false,22)] (by rfl) check22
private def keep20 : List Block := t20 :: keep21
private theorem check20 : Linked rest skin keep20 :=
  linkCons (a := t20) (xs := keep21) ![(false,26),(true,49),(false,9),(false,19)] (by rfl) check21
private def keep19 : List Block := t19 :: keep20
private theorem check19 : Linked rest skin keep19 :=
  linkCons (a := t19) (xs := keep20) ![(true,43),(false,25),(false,18),(false,20)] (by rfl) check20
private def keep18 : List Block := t18 :: keep19
private theorem check18 : Linked rest skin keep18 :=
  linkCons (a := t18) (xs := keep19) ![(false,75),(false,19),(false,1),(false,17)] (by rfl) check19
private def keep17 : List Block := t17 :: keep18
private theorem check17 : Linked rest skin keep17 :=
  linkCons (a := t17) (xs := keep18) ![(false,8),(false,74),(false,16),(false,18)] (by rfl) check18
private def keep16 : List Block := t16 :: keep17
private theorem check16 : Linked rest skin keep16 :=
  linkCons (a := t16) (xs := keep17) ![(false,17),(false,70),(false,7),(true,11)] (by rfl) check17
private def keep15 : List Block := t15 :: keep16
private theorem check15 : Linked rest skin keep15 :=
  linkCons (a := t15) (xs := keep16) ![(true,73),(false,28),(false,13),(false,14)] (by rfl) check16
private def keep14 : List Block := t14 :: keep15
private theorem check14 : Linked rest skin keep14 :=
  linkCons (a := t14) (xs := keep15) ![(false,27),(true,67),(false,12),(false,15)] (by rfl) check15
private def keep13 : List Block := t13 :: keep14
private theorem check13 : Linked rest skin keep13 :=
  linkCons (a := t13) (xs := keep14) ![(false,5),(true,72),(false,15),(true,7)] (by rfl) check14
private def keep12 : List Block := t12 :: keep13
private theorem check12 : Linked rest skin keep12 :=
  linkCons (a := t12) (xs := keep13) ![(true,66),(false,0),(false,14),(true,6)] (by rfl) check13
private def keep11 : List Block := t11 :: keep12
private theorem check11 : Linked rest skin keep11 :=
  linkCons (a := t11) (xs := keep12) ![(false,24),(false,66),(false,5),(false,10)] (by rfl) check12
private def keep10 : List Block := t10 :: keep11
private theorem check10 : Linked rest skin keep10 :=
  linkCons (a := t10) (xs := keep11) ![(false,65),(false,23),(false,9),(false,11)] (by rfl) check11
private def keep9 : List Block := t9 :: keep10
private theorem check9 : Linked rest skin keep9 :=
  linkCons (a := t9) (xs := keep10) ![(false,20),(false,59),(false,10),(false,8)] (by rfl) check10
private def keep8 : List Block := t8 :: keep9
private theorem check8 : Linked rest skin keep8 :=
  linkCons (a := t8) (xs := keep9) ![(false,60),(false,17),(false,7),(false,9)] (by rfl) check9
private def keep7 : List Block := t7 :: keep8
private theorem check7 : Linked rest skin keep7 :=
  linkCons (a := t7) (xs := keep8) ![(false,16),(false,45),(false,8),(false,6)] (by rfl) check8
private def keep6 : List Block := t6 :: keep7
private theorem check6 : Linked rest skin keep6 :=
  linkCons (a := t6) (xs := keep7) ![(false,44),(true,17),(false,4),(false,7)] (by rfl) check7
private def keep5 : List Block := t5 :: keep6
private theorem check5 : Linked rest skin keep5 :=
  linkCons (a := t5) (xs := keep6) ![(false,53),(false,13),(false,11),(true,5)] (by rfl) check6
private def keep4 : List Block := t4 :: keep5
private theorem check4 : Linked rest skin keep4 :=
  linkCons (a := t4) (xs := keep5) ![(false,39),(false,6),(true,16),(true,2)] (by rfl) check5
private def keep3 : List Block := t3 :: keep4
private theorem check3 : Linked rest skin keep3 :=
  linkCons (a := t3) (xs := keep4) ![(false,37),(false,22),(false,0),(false,2)] (by rfl) check4
private def keep2 : List Block := t2 :: keep3
private theorem check2 : Linked rest skin keep2 :=
  linkCons (a := t2) (xs := keep3) ![(false,21),(false,36),(false,1),(false,3)] (by rfl) check3
private def keep1 : List Block := t1 :: keep2
private theorem check1 : Linked rest skin keep1 :=
  linkCons (a := t1) (xs := keep2) ![(false,35),(false,18),(false,2),(true,10)] (by rfl) check2
private def keep0 : List Block := t0 :: keep1
private theorem check0 : Linked rest skin keep0 :=
  linkCons (a := t0) (xs := keep1) ![(false,12),(false,33),(false,3),(true,3)] (by rfl) check1

theorem linked : Linked rest skin rest := check0

#print axioms exposed
#print axioms linked
end PolyHex.TileCert.PA
