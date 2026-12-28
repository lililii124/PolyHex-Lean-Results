import TilePAData
import TileWitness

/-! Full parent and individual frustum covers for PA. -/
namespace PolyHex.TileCert.PA
open Set Cubical Prescribed
open Turns (Point)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private def fullS161 : List Block := t161 :: []
private theorem fullC161 : Certified parent full fullS161 :=
  certCons (a := t161) (xs := [])
    ⟨![[337,370,33,0,436],[8,5,0,0,5],[4,7,0,0,7],[4,3,0,0,5]],![some ⟨⟨0,1,-1⟩,-45864⟩,none,none,none],![0,154,156,160]⟩ (by rfl) certNil
private def fullS160 : List Block := t160 :: fullS161
private theorem fullC160 : Certified parent full fullS160 :=
  certCons (a := t160) (xs := fullS161)
    ⟨![[337,370,33,0,436],[8,5,0,0,5],[4,5,0,0,3],[4,7,0,0,7]],![some ⟨⟨0,1,-1⟩,-45864⟩,none,none,none],![0,152,161,150]⟩ (by rfl) fullC161
private def fullS159 : List Block := t159 :: fullS160
private theorem fullC159 : Certified parent full fullS159 :=
  certCons (a := t159) (xs := fullS160)
    ⟨![[337,370,33,0,436],[1133,806,261,0,1328],[297,256,57,0,566],[559,1282,135,0,1552]],![none,none,none,none],![141,146,158,148]⟩ (by rfl) fullC160
private def fullS158 : List Block := t158 :: fullS159
private theorem fullC158 : Certified parent full fullS158 :=
  certCons (a := t158) (xs := fullS159)
    ⟨![[337,370,33,0,436],[1133,806,261,0,1328],[559,1282,135,0,1552],[267,440,75,0,394]],![none,none,none,none],![140,144,142,159]⟩ (by rfl) fullC159
private def fullS157 : List Block := t157 :: fullS158
private theorem fullC157 : Certified parent full fullS157 :=
  certCons (a := t157) (xs := fullS158)
    ⟨![[337,370,33,0,436],[8,5,0,0,5],[689,550,57,0,1056],[2701,1786,261,0,2308]],![none,none,none,none],![15,149,151,156]⟩ (by rfl) fullC158
private def fullS156 : List Block := t156 :: fullS157
private theorem fullC156 : Certified parent full fullS156 :=
  certCons (a := t156) (xs := fullS157)
    ⟨![[337,370,33,0,436],[8,5,0,0,5],[4,3,0,0,5],[689,550,57,0,1056]],![none,none,none,none],![13,154,157,161]⟩ (by rfl) fullC157
private def fullS155 : List Block := t155 :: fullS156
private theorem fullC155 : Certified parent full fullS155 :=
  certCons (a := t155) (xs := fullS156)
    ⟨![[337,370,33,0,436],[4,7,0,0,7],[1343,2654,135,0,2924],[689,550,57,0,1056]],![none,none,none,none],![54,147,154,153]⟩ (by rfl) fullC156
private def fullS154 : List Block := t154 :: fullS155
private theorem fullC154 : Certified parent full fullS154 :=
  certCons (a := t154) (xs := fullS155)
    ⟨![[337,370,33,0,436],[4,7,0,0,7],[689,550,57,0,1056],[4,3,0,0,5]],![none,none,none,none],![53,156,161,155]⟩ (by rfl) fullC155
private def fullS153 : List Block := t153 :: fullS154
private theorem fullC153 : Certified parent full fullS153 :=
  certCons (a := t153) (xs := fullS154)
    ⟨![[337,370,33,0,436],[4,7,0,0,7],[659,930,75,0,688],[1343,2654,135,0,2924]],![none,none,none,none],![34,145,155,152]⟩ (by rfl) fullC154
private def fullS152 : List Block := t152 :: fullS153
private theorem fullC152 : Certified parent full fullS152 :=
  certCons (a := t152) (xs := fullS153)
    ⟨![[337,370,33,0,436],[4,7,0,0,7],[4,5,0,0,3],[659,930,75,0,688]],![none,none,none,none],![33,150,153,160]⟩ (by rfl) fullC153
private def fullS151 : List Block := t151 :: fullS152
private theorem fullC151 : Certified parent full fullS151 :=
  certCons (a := t151) (xs := fullS152)
    ⟨![[337,370,33,0,436],[8,5,0,0,5],[2701,1786,261,0,2308],[659,930,75,0,688]],![none,none,none,none],![14,143,150,157]⟩ (by rfl) fullC152
private def fullS150 : List Block := t150 :: fullS151
private theorem fullC150 : Certified parent full fullS150 :=
  certCons (a := t150) (xs := fullS151)
    ⟨![[337,370,33,0,436],[8,5,0,0,5],[659,930,75,0,688],[4,5,0,0,3]],![none,none,none,none],![12,152,160,151]⟩ (by rfl) fullC151
private def fullS149 : List Block := t149 :: fullS150
private theorem fullC149 : Certified parent full fullS149 :=
  certCons (a := t149) (xs := fullS150)
    ⟨![[337,370,33,0,436],[1133,806,261,0,1328],[2701,1786,261,0,2308],[689,550,57,0,1056]],![none,none,none,none],![28,157,148,143]⟩ (by rfl) fullC150
private def fullS148 : List Block := t148 :: fullS149
private theorem fullC148 : Certified parent full fullS148 :=
  certCons (a := t148) (xs := fullS149)
    ⟨![[337,370,33,0,436],[1133,806,261,0,1328],[689,550,57,0,1056],[297,256,57,0,566]],![none,none,none,none],![24,146,159,149]⟩ (by rfl) fullC149
private def fullS147 : List Block := t147 :: fullS148
private theorem fullC147 : Certified parent full fullS147 :=
  certCons (a := t147) (xs := fullS148)
    ⟨![[337,370,33,0,436],[559,1282,135,0,1552],[689,550,57,0,1056],[1343,2654,135,0,2924]],![none,none,none,none],![68,155,145,146]⟩ (by rfl) fullC148
private def fullS146 : List Block := t146 :: fullS147
private theorem fullC146 : Certified parent full fullS146 :=
  certCons (a := t146) (xs := fullS147)
    ⟨![[337,370,33,0,436],[559,1282,135,0,1552],[297,256,57,0,566],[689,550,57,0,1056]],![none,none,none,none],![66,148,147,159]⟩ (by rfl) fullC147
private def fullS145 : List Block := t145 :: fullS146
private theorem fullC145 : Certified parent full fullS145 :=
  certCons (a := t145) (xs := fullS146)
    ⟨![[337,370,33,0,436],[559,1282,135,0,1552],[1343,2654,135,0,2924],[659,930,75,0,688]],![none,none,none,none],![38,153,144,147]⟩ (by rfl) fullC146
private def fullS144 : List Block := t144 :: fullS145
private theorem fullC144 : Certified parent full fullS144 :=
  certCons (a := t144) (xs := fullS145)
    ⟨![[337,370,33,0,436],[559,1282,135,0,1552],[659,930,75,0,688],[267,440,75,0,394]],![none,none,none,none],![37,142,158,145]⟩ (by rfl) fullC145
private def fullS143 : List Block := t143 :: fullS144
private theorem fullC143 : Certified parent full fullS143 :=
  certCons (a := t143) (xs := fullS144)
    ⟨![[337,370,33,0,436],[1133,806,261,0,1328],[659,930,75,0,688],[2701,1786,261,0,2308]],![none,none,none,none],![27,151,149,142]⟩ (by rfl) fullC144
private def fullS142 : List Block := t142 :: fullS143
private theorem fullC142 : Certified parent full fullS142 :=
  certCons (a := t142) (xs := fullS143)
    ⟨![[337,370,33,0,436],[1133,806,261,0,1328],[267,440,75,0,394],[659,930,75,0,688]],![none,none,none,none],![22,144,143,158]⟩ (by rfl) fullC143
private def fullS141 : List Block := t141 :: fullS142
private theorem fullC141 : Certified parent full fullS141 :=
  certCons (a := t141) (xs := fullS142)
    ⟨![[976,823,393,0,1336],[1133,806,261,0,1328],[559,1282,135,0,1552],[297,256,57,0,566]],![none,none,none,none],![159,134,136,140]⟩ (by rfl) fullC142
private def fullS140 : List Block := t140 :: fullS141
private theorem fullC140 : Certified parent full fullS140 :=
  certCons (a := t140) (xs := fullS141)
    ⟨![[976,823,393,0,1336],[1133,806,261,0,1328],[267,440,75,0,394],[559,1282,135,0,1552]],![none,none,none,none],![158,132,141,130]⟩ (by rfl) fullC141
private def fullS139 : List Block := t139 :: fullS140
private theorem fullC139 : Certified parent full fullS139 :=
  certCons (a := t139) (xs := fullS140)
    ⟨![[976,823,393,0,1336],[179,86,63,0,176],[51,22,21,0,74],[137,86,105,0,176]],![none,none,none,none],![121,126,138,128]⟩ (by rfl) fullC140
private def fullS138 : List Block := t138 :: fullS139
private theorem fullC138 : Certified parent full fullS138 :=
  certCons (a := t138) (xs := fullS139)
    ⟨![[976,823,393,0,1336],[179,86,63,0,176],[137,86,105,0,176],[163,106,105,0,130]],![none,none,none,none],![120,124,122,139]⟩ (by rfl) fullC139
private def fullS137 : List Block := t137 :: fullS138
private theorem fullC137 : Certified parent full fullS137 :=
  certCons (a := t137) (xs := fullS138)
    ⟨![[976,823,393,0,1336],[1133,806,261,0,1328],[327,205,102,0,542],[1193,704,351,0,1280]],![none,none,none,none],![26,129,131,136]⟩ (by rfl) fullC138
private def fullS136 : List Block := t136 :: fullS137
private theorem fullC136 : Certified parent full fullS136 :=
  certCons (a := t136) (xs := fullS137)
    ⟨![[976,823,393,0,1336],[1133,806,261,0,1328],[297,256,57,0,566],[327,205,102,0,542]],![none,none,none,none],![23,134,137,141]⟩ (by rfl) fullC137
private def fullS135 : List Block := t135 :: fullS136
private theorem fullC135 : Certified parent full fullS135 :=
  certCons (a := t135) (xs := fullS136)
    ⟨![[976,823,393,0,1336],[559,1282,135,0,1552],[253,314,145,0,464],[327,205,102,0,542]],![none,none,none,none],![67,127,134,133]⟩ (by rfl) fullC136
private def fullS134 : List Block := t134 :: fullS135
private theorem fullC134 : Certified parent full fullS134 :=
  certCons (a := t134) (xs := fullS135)
    ⟨![[976,823,393,0,1336],[559,1282,135,0,1552],[327,205,102,0,542],[297,256,57,0,566]],![none,none,none,none],![65,136,141,135]⟩ (by rfl) fullC135
private def fullS133 : List Block := t133 :: fullS134
private theorem fullC133 : Certified parent full fullS133 :=
  certCons (a := t133) (xs := fullS134)
    ⟨![[976,823,393,0,1336],[559,1282,135,0,1552],[971,1031,480,0,1046],[253,314,145,0,464]],![none,none,none,none],![79,125,135,132]⟩ (by rfl) fullC134
private def fullS132 : List Block := t132 :: fullS133
private theorem fullC132 : Certified parent full fullS132 :=
  certCons (a := t132) (xs := fullS133)
    ⟨![[976,823,393,0,1336],[559,1282,135,0,1552],[267,440,75,0,394],[971,1031,480,0,1046]],![none,none,none,none],![36,130,133,140]⟩ (by rfl) fullC133
private def fullS131 : List Block := t131 :: fullS132
private theorem fullC131 : Certified parent full fullS131 :=
  certCons (a := t131) (xs := fullS132)
    ⟨![[976,823,393,0,1336],[1133,806,261,0,1328],[1193,704,351,0,1280],[971,1031,480,0,1046]],![none,none,none,none],![25,123,130,137]⟩ (by rfl) fullC132
private def fullS130 : List Block := t130 :: fullS131
private theorem fullC130 : Certified parent full fullS130 :=
  certCons (a := t130) (xs := fullS131)
    ⟨![[976,823,393,0,1336],[1133,806,261,0,1328],[971,1031,480,0,1046],[267,440,75,0,394]],![none,none,none,none],![21,132,140,131]⟩ (by rfl) fullC131
private def fullS129 : List Block := t129 :: fullS130
private theorem fullC129 : Certified parent full fullS129 :=
  certCons (a := t129) (xs := fullS130)
    ⟨![[976,823,393,0,1336],[179,86,63,0,176],[1193,704,351,0,1280],[327,205,102,0,542]],![none,none,none,none],![20,137,128,123]⟩ (by rfl) fullC130
private def fullS128 : List Block := t128 :: fullS129
private theorem fullC128 : Certified parent full fullS128 :=
  certCons (a := t128) (xs := fullS129)
    ⟨![[976,823,393,0,1336],[179,86,63,0,176],[327,205,102,0,542],[51,22,21,0,74]],![none,none,none,none],![59,126,139,129]⟩ (by rfl) fullC129
private def fullS127 : List Block := t127 :: fullS128
private theorem fullC127 : Certified parent full fullS127 :=
  certCons (a := t127) (xs := fullS128)
    ⟨![[976,823,393,0,1336],[137,86,105,0,176],[327,205,102,0,542],[253,314,145,0,464]],![none,none,none,none],![64,135,125,126]⟩ (by rfl) fullC128
private def fullS126 : List Block := t126 :: fullS127
private theorem fullC126 : Certified parent full fullS126 :=
  certCons (a := t126) (xs := fullS127)
    ⟨![[976,823,393,0,1336],[137,86,105,0,176],[51,22,21,0,74],[327,205,102,0,542]],![none,none,none,none],![62,128,127,139]⟩ (by rfl) fullC127
private def fullS125 : List Block := t125 :: fullS126
private theorem fullC125 : Certified parent full fullS125 :=
  certCons (a := t125) (xs := fullS126)
    ⟨![[976,823,393,0,1336],[137,86,105,0,176],[253,314,145,0,464],[971,1031,480,0,1046]],![none,none,none,none],![78,133,124,127]⟩ (by rfl) fullC126
private def fullS124 : List Block := t124 :: fullS125
private theorem fullC124 : Certified parent full fullS124 :=
  certCons (a := t124) (xs := fullS125)
    ⟨![[976,823,393,0,1336],[137,86,105,0,176],[971,1031,480,0,1046],[163,106,105,0,130]],![none,none,none,none],![81,122,138,125]⟩ (by rfl) fullC125
private def fullS123 : List Block := t123 :: fullS124
private theorem fullC123 : Certified parent full fullS123 :=
  certCons (a := t123) (xs := fullS124)
    ⟨![[976,823,393,0,1336],[179,86,63,0,176],[971,1031,480,0,1046],[1193,704,351,0,1280]],![none,none,none,none],![19,131,129,122]⟩ (by rfl) fullC124
private def fullS122 : List Block := t122 :: fullS123
private theorem fullC122 : Certified parent full fullS122 :=
  certCons (a := t122) (xs := fullS123)
    ⟨![[976,823,393,0,1336],[179,86,63,0,176],[163,106,105,0,130],[971,1031,480,0,1046]],![none,none,none,none],![80,124,123,138]⟩ (by rfl) fullC123
private def fullS121 : List Block := t121 :: fullS122
private theorem fullC121 : Certified parent full fullS121 :=
  certCons (a := t121) (xs := fullS122)
    ⟨![[92,32,63,0,65],[179,86,63,0,176],[137,86,105,0,176],[51,22,21,0,74]],![none,none,none,none],![139,114,116,120]⟩ (by rfl) fullC122
private def fullS120 : List Block := t120 :: fullS121
private theorem fullC120 : Certified parent full fullS120 :=
  certCons (a := t120) (xs := fullS121)
    ⟨![[92,32,63,0,65],[179,86,63,0,176],[163,106,105,0,130],[137,86,105,0,176]],![none,none,none,none],![138,112,121,110]⟩ (by rfl) fullC121
private def fullS119 : List Block := t119 :: fullS120
private theorem fullC119 : Certified parent full fullS119 :=
  certCons (a := t119) (xs := fullS120)
    ⟨![[92,32,63,0,65],[11,2,7,0,4],[11,0,9,0,4],[9,2,9,0,4]],![none,none,none,none],![101,106,118,108]⟩ (by rfl) fullC120
private def fullS118 : List Block := t118 :: fullS119
private theorem fullC118 : Certified parent full fullS118 :=
  certCons (a := t118) (xs := fullS119)
    ⟨![[92,32,63,0,65],[11,2,7,0,4],[9,2,9,0,4],[9,4,7,0,4]],![none,none,none,none],![100,104,102,119]⟩ (by rfl) fullC119
private def fullS117 : List Block := t117 :: fullS118
private theorem fullC117 : Certified parent full fullS117 :=
  certCons (a := t117) (xs := fullS118)
    ⟨![[92,32,63,0,65],[179,86,63,0,176],[64,11,42,0,51],[205,64,105,0,130]],![none,none,none,none],![60,109,111,116]⟩ (by rfl) fullC118
private def fullS116 : List Block := t116 :: fullS117
private theorem fullC116 : Certified parent full fullS116 :=
  certCons (a := t116) (xs := fullS117)
    ⟨![[92,32,63,0,65],[179,86,63,0,176],[51,22,21,0,74],[64,11,42,0,51]],![none,none,none,none],![58,114,117,121]⟩ (by rfl) fullC117
private def fullS115 : List Block := t115 :: fullS116
private theorem fullC115 : Certified parent full fullS115 :=
  certCons (a := t115) (xs := fullS116)
    ⟨![[92,32,63,0,65],[137,86,105,0,176],[163,64,147,0,130],[64,11,42,0,51]],![none,none,none,none],![63,107,114,113]⟩ (by rfl) fullC116
private def fullS114 : List Block := t114 :: fullS115
private theorem fullC114 : Certified parent full fullS114 :=
  certCons (a := t114) (xs := fullS115)
    ⟨![[92,32,63,0,65],[137,86,105,0,176],[64,11,42,0,51],[51,22,21,0,74]],![none,none,none,none],![61,116,121,115]⟩ (by rfl) fullC115
private def fullS113 : List Block := t113 :: fullS114
private theorem fullC113 : Certified parent full fullS113 :=
  certCons (a := t113) (xs := fullS114)
    ⟨![[92,32,63,0,65],[137,86,105,0,176],[176,95,126,0,107],[163,64,147,0,130]],![none,none,none,none],![76,105,115,112]⟩ (by rfl) fullC114
private def fullS112 : List Block := t112 :: fullS113
private theorem fullC112 : Certified parent full fullS112 :=
  certCons (a := t112) (xs := fullS113)
    ⟨![[92,32,63,0,65],[137,86,105,0,176],[163,106,105,0,130],[176,95,126,0,107]],![none,none,none,none],![81,110,113,120]⟩ (by rfl) fullC113
private def fullS111 : List Block := t111 :: fullS112
private theorem fullC111 : Certified parent full fullS111 :=
  certCons (a := t111) (xs := fullS112)
    ⟨![[92,32,63,0,65],[179,86,63,0,176],[205,64,105,0,130],[176,95,126,0,107]],![none,none,none,none],![74,103,110,117]⟩ (by rfl) fullC112
private def fullS110 : List Block := t110 :: fullS111
private theorem fullC110 : Certified parent full fullS110 :=
  certCons (a := t110) (xs := fullS111)
    ⟨![[92,32,63,0,65],[179,86,63,0,176],[176,95,126,0,107],[163,106,105,0,130]],![none,none,none,none],![80,112,120,111]⟩ (by rfl) fullC111
private def fullS109 : List Block := t109 :: fullS110
private theorem fullC109 : Certified parent full fullS109 :=
  certCons (a := t109) (xs := fullS110)
    ⟨![[92,32,63,0,65],[11,2,7,0,4],[205,64,105,0,130],[64,11,42,0,51]],![none,none,none,none],![46,117,108,103]⟩ (by rfl) fullC110
private def fullS108 : List Block := t108 :: fullS109
private theorem fullC108 : Certified parent full fullS108 :=
  certCons (a := t108) (xs := fullS109)
    ⟨![[92,32,63,0,65],[11,2,7,0,4],[64,11,42,0,51],[11,0,9,0,4]],![none,none,none,none],![43,106,119,109]⟩ (by rfl) fullC109
private def fullS107 : List Block := t107 :: fullS108
private theorem fullC107 : Certified parent full fullS107 :=
  certCons (a := t107) (xs := fullS108)
    ⟨![[92,32,63,0,65],[9,2,9,0,4],[64,11,42,0,51],[163,64,147,0,130]],![none,none,none,none],![52,115,105,106]⟩ (by rfl) fullC108
private def fullS106 : List Block := t106 :: fullS107
private theorem fullC106 : Certified parent full fullS106 :=
  certCons (a := t106) (xs := fullS107)
    ⟨![[92,32,63,0,65],[9,2,9,0,4],[11,0,9,0,4],[64,11,42,0,51]],![none,none,none,none],![48,108,107,119]⟩ (by rfl) fullC107
private def fullS105 : List Block := t105 :: fullS106
private theorem fullC105 : Certified parent full fullS105 :=
  certCons (a := t105) (xs := fullS106)
    ⟨![[92,32,63,0,65],[9,2,9,0,4],[163,64,147,0,130],[176,95,126,0,107]],![none,none,none,none],![73,113,104,107]⟩ (by rfl) fullC106
private def fullS104 : List Block := t104 :: fullS105
private theorem fullC104 : Certified parent full fullS104 :=
  certCons (a := t104) (xs := fullS105)
    ⟨![[92,32,63,0,65],[9,2,9,0,4],[176,95,126,0,107],[9,4,7,0,4]],![none,none,none,none],![72,102,118,105]⟩ (by rfl) fullC105
private def fullS103 : List Block := t103 :: fullS104
private theorem fullC103 : Certified parent full fullS103 :=
  certCons (a := t103) (xs := fullS104)
    ⟨![[92,32,63,0,65],[11,2,7,0,4],[176,95,126,0,107],[205,64,105,0,130]],![none,none,none,none],![71,111,109,102]⟩ (by rfl) fullC104
private def fullS102 : List Block := t102 :: fullS103
private theorem fullC102 : Certified parent full fullS102 :=
  certCons (a := t102) (xs := fullS103)
    ⟨![[92,32,63,0,65],[11,2,7,0,4],[9,4,7,0,4],[176,95,126,0,107]],![none,none,none,none],![69,104,103,118]⟩ (by rfl) fullC103
private def fullS101 : List Block := t101 :: fullS102
private theorem fullC101 : Certified parent full fullS101 :=
  certCons (a := t101) (xs := fullS102)
    ⟨![[11,1,10,0,2],[11,2,7,0,4],[9,2,9,0,4],[11,0,9,0,4]],![none,none,none,none],![119,94,96,100]⟩ (by rfl) fullC102
private def fullS100 : List Block := t100 :: fullS101
private theorem fullC100 : Certified parent full fullS100 :=
  certCons (a := t100) (xs := fullS101)
    ⟨![[11,1,10,0,2],[11,2,7,0,4],[9,4,7,0,4],[9,2,9,0,4]],![none,none,none,none],![118,92,101,90]⟩ (by rfl) fullC101
private def fullS99 : List Block := t99 :: fullS100
private theorem fullC99 : Certified parent full fullS99 :=
  certCons (a := t99) (xs := fullS100)
    ⟨![[11,1,10,0,2],[1,0,0,0,0],[0,0,0,1,0],[0,0,1,0,0]],![some ⟨⟨0,0,1⟩,0⟩,none,none,none],![0,86,98,88]⟩ (by rfl) fullC100
private def fullS98 : List Block := t98 :: fullS99
private theorem fullC98 : Certified parent full fullS98 :=
  certCons (a := t98) (xs := fullS99)
    ⟨![[11,1,10,0,2],[1,0,0,0,0],[0,0,1,0,0],[0,1,0,0,0]],![some ⟨⟨0,0,1⟩,0⟩,none,none,none],![0,84,82,99]⟩ (by rfl) fullC99
private def fullS97 : List Block := t97 :: fullS98
private theorem fullC97 : Certified parent full fullS97 :=
  certCons (a := t97) (xs := fullS98)
    ⟨![[11,1,10,0,2],[11,2,7,0,4],[2,9,0,11,4],[13,2,7,0,4]],![none,none,none,none],![44,89,91,96]⟩ (by rfl) fullC98
private def fullS96 : List Block := t96 :: fullS97
private theorem fullC96 : Certified parent full fullS96 :=
  certCons (a := t96) (xs := fullS97)
    ⟨![[11,1,10,0,2],[11,2,7,0,4],[11,0,9,0,4],[2,9,0,11,4]],![none,none,none,none],![42,94,97,101]⟩ (by rfl) fullC97
private def fullS95 : List Block := t95 :: fullS96
private theorem fullC95 : Certified parent full fullS95 :=
  certCons (a := t95) (xs := fullS96)
    ⟨![[11,1,10,0,2],[9,2,9,0,4],[9,2,11,0,4],[2,9,0,11,4]],![none,none,none,none],![51,87,94,93]⟩ (by rfl) fullC96
private def fullS94 : List Block := t94 :: fullS95
private theorem fullC94 : Certified parent full fullS94 :=
  certCons (a := t94) (xs := fullS95)
    ⟨![[11,1,10,0,2],[9,2,9,0,4],[2,9,0,11,4],[11,0,9,0,4]],![none,none,none,none],![47,96,101,95]⟩ (by rfl) fullC95
private def fullS93 : List Block := t93 :: fullS94
private theorem fullC93 : Certified parent full fullS93 :=
  certCons (a := t93) (xs := fullS94)
    ⟨![[11,1,10,0,2],[9,2,9,0,4],[9,6,7,0,4],[9,2,11,0,4]],![none,none,none,none],![49,85,95,92]⟩ (by rfl) fullC94
private def fullS92 : List Block := t92 :: fullS93
private theorem fullC92 : Certified parent full fullS92 :=
  certCons (a := t92) (xs := fullS93)
    ⟨![[11,1,10,0,2],[9,2,9,0,4],[9,4,7,0,4],[9,6,7,0,4]],![none,none,none,none],![72,90,93,100]⟩ (by rfl) fullC93
private def fullS91 : List Block := t91 :: fullS92
private theorem fullC91 : Certified parent full fullS91 :=
  certCons (a := t91) (xs := fullS92)
    ⟨![[11,1,10,0,2],[11,2,7,0,4],[13,2,7,0,4],[9,6,7,0,4]],![none,none,none,none],![70,83,90,97]⟩ (by rfl) fullC92
private def fullS90 : List Block := t90 :: fullS91
private theorem fullC90 : Certified parent full fullS90 :=
  certCons (a := t90) (xs := fullS91)
    ⟨![[11,1,10,0,2],[11,2,7,0,4],[9,6,7,0,4],[9,4,7,0,4]],![none,none,none,none],![69,92,100,91]⟩ (by rfl) fullC91
private def fullS89 : List Block := t89 :: fullS90
private theorem fullC89 : Certified parent full fullS89 :=
  certCons (a := t89) (xs := fullS90)
    ⟨![[11,1,10,0,2],[1,0,0,0,0],[13,2,7,0,4],[2,9,0,11,4]],![none,none,none,none],![6,97,88,83]⟩ (by rfl) fullC90
private def fullS88 : List Block := t88 :: fullS89
private theorem fullC88 : Certified parent full fullS88 :=
  certCons (a := t88) (xs := fullS89)
    ⟨![[11,1,10,0,2],[1,0,0,0,0],[2,9,0,11,4],[0,0,0,1,0]],![none,none,none,none],![4,86,99,89]⟩ (by rfl) fullC89
private def fullS87 : List Block := t87 :: fullS88
private theorem fullC87 : Certified parent full fullS87 :=
  certCons (a := t87) (xs := fullS88)
    ⟨![[11,1,10,0,2],[0,0,1,0,0],[2,9,0,11,4],[9,2,11,0,4]],![none,none,none,none],![41,95,85,86]⟩ (by rfl) fullC88
private def fullS86 : List Block := t86 :: fullS87
private theorem fullC86 : Certified parent full fullS86 :=
  certCons (a := t86) (xs := fullS87)
    ⟨![[11,1,10,0,2],[0,0,1,0,0],[0,0,0,1,0],[2,9,0,11,4]],![none,none,none,none],![39,88,87,99]⟩ (by rfl) fullC87
private def fullS85 : List Block := t85 :: fullS86
private theorem fullC85 : Certified parent full fullS85 :=
  certCons (a := t85) (xs := fullS86)
    ⟨![[11,1,10,0,2],[0,0,1,0,0],[9,2,11,0,4],[9,6,7,0,4]],![none,none,none,none],![40,93,84,87]⟩ (by rfl) fullC86
private def fullS84 : List Block := t84 :: fullS85
private theorem fullC84 : Certified parent full fullS84 :=
  certCons (a := t84) (xs := fullS85)
    ⟨![[11,1,10,0,2],[0,0,1,0,0],[9,6,7,0,4],[0,1,0,0,0]],![none,none,none,none],![29,82,98,85]⟩ (by rfl) fullC85
private def fullS83 : List Block := t83 :: fullS84
private theorem fullC83 : Certified parent full fullS83 :=
  certCons (a := t83) (xs := fullS84)
    ⟨![[11,1,10,0,2],[1,0,0,0,0],[9,6,7,0,4],[13,2,7,0,4]],![none,none,none,none],![16,91,89,82]⟩ (by rfl) fullC84
private def fullS82 : List Block := t82 :: fullS83
private theorem fullC82 : Certified parent full fullS82 :=
  certCons (a := t82) (xs := fullS83)
    ⟨![[11,1,10,0,2],[1,0,0,0,0],[0,1,0,0,0],[9,6,7,0,4]],![none,none,none,none],![1,84,83,98]⟩ (by rfl) fullC83
private def fullS81 : List Block := t81 :: fullS82
private theorem fullC81 : Certified parent full fullS81 :=
  certCons (a := t81) (xs := fullS82)
    ⟨![[137,86,105,0,176],[163,106,105,0,130],[176,95,126,0,107],[971,1031,480,0,1046]],![none,none,none,none],![80,77,124,112]⟩ (by rfl) fullC82
private def fullS80 : List Block := t80 :: fullS81
private theorem fullC80 : Certified parent full fullS80 :=
  certCons (a := t80) (xs := fullS81)
    ⟨![[163,106,105,0,130],[179,86,63,0,176],[176,95,126,0,107],[971,1031,480,0,1046]],![none,none,none,none],![75,81,122,110]⟩ (by rfl) fullC81
private def fullS79 : List Block := t79 :: fullS80
private theorem fullC79 : Certified parent full fullS79 :=
  certCons (a := t79) (xs := fullS80)
    ⟨![[559,1282,135,0,1552],[9,6,7,0,4],[971,1031,480,0,1046],[253,314,145,0,464]],![none,none,none,none],![78,133,57,35]⟩ (by rfl) fullC80
private def fullS78 : List Block := t78 :: fullS79
private theorem fullC78 : Certified parent full fullS78 :=
  certCons (a := t78) (xs := fullS79)
    ⟨![[9,6,7,0,4],[137,86,105,0,176],[971,1031,480,0,1046],[253,314,145,0,464]],![none,none,none,none],![125,79,56,77]⟩ (by rfl) fullC79
private def fullS77 : List Block := t77 :: fullS78
private theorem fullC77 : Certified parent full fullS77 :=
  certCons (a := t77) (xs := fullS78)
    ⟨![[9,6,7,0,4],[137,86,105,0,176],[176,95,126,0,107],[971,1031,480,0,1046]],![none,none,none,none],![81,75,78,76]⟩ (by rfl) fullC78
private def fullS76 : List Block := t76 :: fullS77
private theorem fullC76 : Certified parent full fullS76 :=
  certCons (a := t76) (xs := fullS77)
    ⟨![[137,86,105,0,176],[9,6,7,0,4],[176,95,126,0,107],[163,64,147,0,130]],![none,none,none,none],![73,113,55,77]⟩ (by rfl) fullC77
private def fullS75 : List Block := t75 :: fullS76
private theorem fullC75 : Certified parent full fullS75 :=
  certCons (a := t75) (xs := fullS76)
    ⟨![[179,86,63,0,176],[9,6,7,0,4],[176,95,126,0,107],[971,1031,480,0,1046]],![none,none,none,none],![77,80,18,74]⟩ (by rfl) fullC76
private def fullS74 : List Block := t74 :: fullS75
private theorem fullC74 : Certified parent full fullS74 :=
  certCons (a := t74) (xs := fullS75)
    ⟨![[179,86,63,0,176],[9,6,7,0,4],[205,64,105,0,130],[176,95,126,0,107]],![none,none,none,none],![71,111,75,17]⟩ (by rfl) fullC75
private def fullS73 : List Block := t73 :: fullS74
private theorem fullC73 : Certified parent full fullS73 :=
  certCons (a := t73) (xs := fullS74)
    ⟨![[9,6,7,0,4],[9,2,9,0,4],[176,95,126,0,107],[163,64,147,0,130]],![none,none,none,none],![105,76,50,72]⟩ (by rfl) fullC74
private def fullS72 : List Block := t72 :: fullS73
private theorem fullC72 : Certified parent full fullS72 :=
  certCons (a := t72) (xs := fullS73)
    ⟨![[9,2,9,0,4],[9,4,7,0,4],[9,6,7,0,4],[176,95,126,0,107]],![none,none,none,none],![69,73,104,92]⟩ (by rfl) fullC73
private def fullS71 : List Block := t71 :: fullS72
private theorem fullC71 : Certified parent full fullS71 :=
  certCons (a := t71) (xs := fullS72)
    ⟨![[9,6,7,0,4],[11,2,7,0,4],[205,64,105,0,130],[176,95,126,0,107]],![none,none,none,none],![103,74,69,70]⟩ (by rfl) fullC72
private def fullS70 : List Block := t70 :: fullS71
private theorem fullC70 : Certified parent full fullS70 :=
  certCons (a := t70) (xs := fullS71)
    ⟨![[11,2,7,0,4],[13,2,7,0,4],[9,6,7,0,4],[205,64,105,0,130]],![none,none,none,none],![16,71,45,91]⟩ (by rfl) fullC71
private def fullS69 : List Block := t69 :: fullS70
private theorem fullC69 : Certified parent full fullS69 :=
  certCons (a := t69) (xs := fullS70)
    ⟨![[9,4,7,0,4],[11,2,7,0,4],[9,6,7,0,4],[176,95,126,0,107]],![none,none,none,none],![71,72,102,90]⟩ (by rfl) fullC70
private def fullS68 : List Block := t68 :: fullS69
private theorem fullC68 : Certified parent full fullS68 :=
  certCons (a := t68) (xs := fullS69)
    ⟨![[0,0,0,0,1],[559,1282,135,0,1552],[1343,2654,135,0,2924],[689,550,57,0,1056]],![none,none,none,none],![147,54,66,32]⟩ (by rfl) fullC69
private def fullS67 : List Block := t67 :: fullS68
private theorem fullC67 : Certified parent full fullS67 :=
  certCons (a := t67) (xs := fullS68)
    ⟨![[559,1282,135,0,1552],[0,0,0,0,1],[253,314,145,0,464],[327,205,102,0,542]],![none,none,none,none],![64,135,65,57]⟩ (by rfl) fullC68
private def fullS66 : List Block := t66 :: fullS67
private theorem fullC66 : Certified parent full fullS66 :=
  certCons (a := t66) (xs := fullS67)
    ⟨![[559,1282,135,0,1552],[0,0,0,0,1],[297,256,57,0,566],[689,550,57,0,1056]],![none,none,none,none],![11,146,68,65]⟩ (by rfl) fullC67
private def fullS65 : List Block := t65 :: fullS66
private theorem fullC65 : Certified parent full fullS65 :=
  certCons (a := t65) (xs := fullS66)
    ⟨![[0,0,0,0,1],[559,1282,135,0,1552],[297,256,57,0,566],[327,205,102,0,542]],![none,none,none,none],![134,10,67,66]⟩ (by rfl) fullC66
private def fullS64 : List Block := t64 :: fullS65
private theorem fullC64 : Certified parent full fullS64 :=
  certCons (a := t64) (xs := fullS65)
    ⟨![[0,0,0,0,1],[137,86,105,0,176],[253,314,145,0,464],[327,205,102,0,542]],![none,none,none,none],![127,67,62,56]⟩ (by rfl) fullC65
private def fullS63 : List Block := t63 :: fullS64
private theorem fullC63 : Certified parent full fullS63 :=
  certCons (a := t63) (xs := fullS64)
    ⟨![[137,86,105,0,176],[0,0,0,0,1],[163,64,147,0,130],[64,11,42,0,51]],![none,none,none,none],![52,115,61,55]⟩ (by rfl) fullC64
private def fullS62 : List Block := t62 :: fullS63
private theorem fullC62 : Certified parent full fullS62 :=
  certCons (a := t62) (xs := fullS63)
    ⟨![[137,86,105,0,176],[0,0,0,0,1],[51,22,21,0,74],[327,205,102,0,542]],![none,none,none,none],![59,126,64,61]⟩ (by rfl) fullC63
private def fullS61 : List Block := t61 :: fullS62
private theorem fullC61 : Certified parent full fullS61 :=
  certCons (a := t61) (xs := fullS62)
    ⟨![[0,0,0,0,1],[137,86,105,0,176],[51,22,21,0,74],[64,11,42,0,51]],![none,none,none,none],![114,58,63,62]⟩ (by rfl) fullC62
private def fullS60 : List Block := t60 :: fullS61
private theorem fullC60 : Certified parent full fullS60 :=
  certCons (a := t60) (xs := fullS61)
    ⟨![[0,0,0,0,1],[179,86,63,0,176],[205,64,105,0,130],[64,11,42,0,51]],![none,none,none,none],![117,46,58,8]⟩ (by rfl) fullC61
private def fullS59 : List Block := t59 :: fullS60
private theorem fullC59 : Certified parent full fullS59 :=
  certCons (a := t59) (xs := fullS60)
    ⟨![[0,0,0,0,1],[179,86,63,0,176],[51,22,21,0,74],[327,205,102,0,542]],![none,none,none,none],![128,62,9,58]⟩ (by rfl) fullC60
private def fullS58 : List Block := t58 :: fullS59
private theorem fullC58 : Certified parent full fullS58 :=
  certCons (a := t58) (xs := fullS59)
    ⟨![[179,86,63,0,176],[0,0,0,0,1],[51,22,21,0,74],[64,11,42,0,51]],![none,none,none,none],![61,116,60,59]⟩ (by rfl) fullC59
private def fullS57 : List Block := t57 :: fullS58
private theorem fullC57 : Certified parent full fullS57 :=
  certCons (a := t57) (xs := fullS58)
    ⟨![[0,0,0,0,1],[9,6,7,0,4],[559,1282,135,0,1552],[253,314,145,0,464]],![none,none,none,none],![79,67,56,31]⟩ (by rfl) fullC58
private def fullS56 : List Block := t56 :: fullS57
private theorem fullC56 : Certified parent full fullS56 :=
  certCons (a := t56) (xs := fullS57)
    ⟨![[9,6,7,0,4],[0,0,0,0,1],[137,86,105,0,176],[253,314,145,0,464]],![none,none,none,none],![64,78,57,55]⟩ (by rfl) fullC57
private def fullS55 : List Block := t55 :: fullS56
private theorem fullC55 : Certified parent full fullS55 :=
  certCons (a := t55) (xs := fullS56)
    ⟨![[0,0,0,0,1],[9,6,7,0,4],[137,86,105,0,176],[163,64,147,0,130]],![none,none,none,none],![76,63,50,56]⟩ (by rfl) fullC56
private def fullS54 : List Block := t54 :: fullS55
private theorem fullC54 : Certified parent full fullS54 :=
  certCons (a := t54) (xs := fullS55)
    ⟨![[4,7,0,0,7],[0,0,0,0,1],[1343,2654,135,0,2924],[689,550,57,0,1056]],![none,none,none,none],![68,155,53,30]⟩ (by rfl) fullC55
private def fullS53 : List Block := t53 :: fullS54
private theorem fullC53 : Certified parent full fullS53 :=
  certCons (a := t53) (xs := fullS54)
    ⟨![[0,0,0,0,1],[4,7,0,0,7],[4,3,0,0,5],[689,550,57,0,1056]],![none,none,none,some ⟨⟨0,1,-1⟩,-45864⟩],![154,5,54,0]⟩ (by rfl) fullC54
private def fullS52 : List Block := t52 :: fullS53
private theorem fullC52 : Certified parent full fullS52 :=
  certCons (a := t52) (xs := fullS53)
    ⟨![[0,0,0,0,1],[9,2,9,0,4],[163,64,147,0,130],[64,11,42,0,51]],![none,none,none,none],![107,63,48,50]⟩ (by rfl) fullC53
private def fullS51 : List Block := t51 :: fullS52
private theorem fullC51 : Certified parent full fullS51 :=
  certCons (a := t51) (xs := fullS52)
    ⟨![[9,2,9,0,4],[0,0,0,0,1],[9,2,11,0,4],[2,9,0,11,4]],![none,none,none,none],![41,95,47,49]⟩ (by rfl) fullC52
private def fullS50 : List Block := t50 :: fullS51
private theorem fullC50 : Certified parent full fullS50 :=
  certCons (a := t50) (xs := fullS51)
    ⟨![[0,0,0,0,1],[9,2,9,0,4],[9,6,7,0,4],[163,64,147,0,130]],![none,none,none,none],![73,55,52,49]⟩ (by rfl) fullC51
private def fullS49 : List Block := t49 :: fullS50
private theorem fullC49 : Certified parent full fullS49 :=
  certCons (a := t49) (xs := fullS50)
    ⟨![[9,2,9,0,4],[0,0,0,0,1],[9,6,7,0,4],[9,2,11,0,4]],![none,none,none,none],![40,93,51,50]⟩ (by rfl) fullC50
private def fullS48 : List Block := t48 :: fullS49
private theorem fullC48 : Certified parent full fullS48 :=
  certCons (a := t48) (xs := fullS49)
    ⟨![[9,2,9,0,4],[0,0,0,0,1],[11,0,9,0,4],[64,11,42,0,51]],![none,none,none,none],![43,106,52,47]⟩ (by rfl) fullC49
private def fullS47 : List Block := t47 :: fullS48
private theorem fullC47 : Certified parent full fullS47 :=
  certCons (a := t47) (xs := fullS48)
    ⟨![[0,0,0,0,1],[9,2,9,0,4],[11,0,9,0,4],[2,9,0,11,4]],![none,none,none,none],![94,42,51,48]⟩ (by rfl) fullC48
private def fullS46 : List Block := t46 :: fullS47
private theorem fullC46 : Certified parent full fullS46 :=
  certCons (a := t46) (xs := fullS47)
    ⟨![[11,2,7,0,4],[0,0,0,0,1],[205,64,105,0,130],[64,11,42,0,51]],![none,none,none,none],![60,109,43,45]⟩ (by rfl) fullC47
private def fullS45 : List Block := t45 :: fullS46
private theorem fullC45 : Certified parent full fullS45 :=
  certCons (a := t45) (xs := fullS46)
    ⟨![[11,2,7,0,4],[0,0,0,0,1],[13,2,7,0,4],[205,64,105,0,130]],![none,none,none,none],![7,70,46,44]⟩ (by rfl) fullC46
private def fullS44 : List Block := t44 :: fullS45
private theorem fullC44 : Certified parent full fullS44 :=
  certCons (a := t44) (xs := fullS45)
    ⟨![[0,0,0,0,1],[11,2,7,0,4],[13,2,7,0,4],[2,9,0,11,4]],![none,none,none,none],![97,6,42,45]⟩ (by rfl) fullC45
private def fullS43 : List Block := t43 :: fullS44
private theorem fullC43 : Certified parent full fullS43 :=
  certCons (a := t43) (xs := fullS44)
    ⟨![[0,0,0,0,1],[11,2,7,0,4],[11,0,9,0,4],[64,11,42,0,51]],![none,none,none,none],![108,48,46,42]⟩ (by rfl) fullC44
private def fullS42 : List Block := t42 :: fullS43
private theorem fullC42 : Certified parent full fullS42 :=
  certCons (a := t42) (xs := fullS43)
    ⟨![[11,2,7,0,4],[0,0,0,0,1],[11,0,9,0,4],[2,9,0,11,4]],![none,none,none,none],![47,96,44,43]⟩ (by rfl) fullC43
private def fullS41 : List Block := t41 :: fullS42
private theorem fullC41 : Certified parent full fullS41 :=
  certCons (a := t41) (xs := fullS42)
    ⟨![[0,0,0,0,1],[0,0,1,0,0],[9,2,11,0,4],[2,9,0,11,4]],![none,none,none,none],![87,51,39,40]⟩ (by rfl) fullC42
private def fullS40 : List Block := t40 :: fullS41
private theorem fullC40 : Certified parent full fullS40 :=
  certCons (a := t40) (xs := fullS41)
    ⟨![[0,0,0,0,1],[0,0,1,0,0],[9,6,7,0,4],[9,2,11,0,4]],![none,none,none,none],![85,49,41,29]⟩ (by rfl) fullC41
private def fullS39 : List Block := t39 :: fullS40
private theorem fullC39 : Certified parent full fullS39 :=
  certCons (a := t39) (xs := fullS40)
    ⟨![[0,0,0,1,0],[0,0,1,0,0],[0,0,0,0,1],[2,9,0,11,4]],![none,none,none,some ⟨⟨0,-1,-1⟩,-45864⟩],![41,4,86,0]⟩ (by rfl) fullC40
private def fullS38 : List Block := t38 :: fullS39
private theorem fullC38 : Certified parent full fullS38 :=
  certCons (a := t38) (xs := fullS39)
    ⟨![[0,1,0,0,0],[559,1282,135,0,1552],[659,930,75,0,688],[1343,2654,135,0,2924]],![none,none,none,none],![145,34,32,37]⟩ (by rfl) fullC39
private def fullS37 : List Block := t37 :: fullS38
private theorem fullC37 : Certified parent full fullS37 :=
  certCons (a := t37) (xs := fullS38)
    ⟨![[267,440,75,0,394],[0,1,0,0,0],[559,1282,135,0,1552],[659,930,75,0,688]],![none,none,none,none],![38,144,3,36]⟩ (by rfl) fullC38
private def fullS36 : List Block := t36 :: fullS37
private theorem fullC36 : Certified parent full fullS36 :=
  certCons (a := t36) (xs := fullS37)
    ⟨![[0,1,0,0,0],[267,440,75,0,394],[559,1282,135,0,1552],[971,1031,480,0,1046]],![none,none,none,none],![132,35,2,37]⟩ (by rfl) fullC37
private def fullS35 : List Block := t35 :: fullS36
private theorem fullC35 : Certified parent full fullS35 :=
  certCons (a := t35) (xs := fullS36)
    ⟨![[9,6,7,0,4],[0,1,0,0,0],[559,1282,135,0,1552],[971,1031,480,0,1046]],![none,none,none,none],![36,79,1,31]⟩ (by rfl) fullC36
private def fullS34 : List Block := t34 :: fullS35
private theorem fullC34 : Certified parent full fullS34 :=
  certCons (a := t34) (xs := fullS35)
    ⟨![[4,7,0,0,7],[0,1,0,0,0],[659,930,75,0,688],[1343,2654,135,0,2924]],![none,none,none,none],![38,153,30,33]⟩ (by rfl) fullC35
private def fullS33 : List Block := t33 :: fullS34
private theorem fullC33 : Certified parent full fullS33 :=
  certCons (a := t33) (xs := fullS34)
    ⟨![[0,1,0,0,0],[4,5,0,0,3],[4,7,0,0,7],[659,930,75,0,688]],![none,none,none,some ⟨⟨0,1,-1⟩,-45864⟩],![152,34,0,0]⟩ (by rfl) fullC34
private def fullS32 : List Block := t32 :: fullS33
private theorem fullC32 : Certified parent full fullS32 :=
  certCons (a := t32) (xs := fullS33)
    ⟨![[0,1,0,0,0],[0,0,0,0,1],[559,1282,135,0,1552],[1343,2654,135,0,2924]],![none,none,none,none],![68,38,30,31]⟩ (by rfl) fullC33
private def fullS31 : List Block := t31 :: fullS32
private theorem fullC31 : Certified parent full fullS31 :=
  certCons (a := t31) (xs := fullS32)
    ⟨![[0,1,0,0,0],[0,0,0,0,1],[9,6,7,0,4],[559,1282,135,0,1552]],![none,none,none,none],![57,35,32,29]⟩ (by rfl) fullC32
private def fullS30 : List Block := t30 :: fullS31
private theorem fullC30 : Certified parent full fullS30 :=
  certCons (a := t30) (xs := fullS31)
    ⟨![[0,0,0,0,1],[0,1,0,0,0],[4,7,0,0,7],[1343,2654,135,0,2924]],![none,none,none,some ⟨⟨0,1,-1⟩,-45864⟩],![34,54,32,0]⟩ (by rfl) fullC31
private def fullS29 : List Block := t29 :: fullS30
private theorem fullC29 : Certified parent full fullS29 :=
  certCons (a := t29) (xs := fullS30)
    ⟨![[0,0,1,0,0],[0,1,0,0,0],[0,0,0,0,1],[9,6,7,0,4]],![none,none,none,some ⟨⟨-1,0,-1⟩,-45864⟩],![31,40,84,0]⟩ (by rfl) fullC30
private def fullS28 : List Block := t28 :: fullS29
private theorem fullC28 : Certified parent full fullS28 :=
  certCons (a := t28) (xs := fullS29)
    ⟨![[1133,806,261,0,1328],[1,0,0,0,0],[2701,1786,261,0,2308],[689,550,57,0,1056]],![none,none,none,none],![15,149,24,27]⟩ (by rfl) fullC29
private def fullS27 : List Block := t27 :: fullS28
private theorem fullC27 : Certified parent full fullS27 :=
  certCons (a := t27) (xs := fullS28)
    ⟨![[1,0,0,0,0],[1133,806,261,0,1328],[2701,1786,261,0,2308],[659,930,75,0,688]],![none,none,none,none],![143,14,22,28]⟩ (by rfl) fullC28
private def fullS26 : List Block := t26 :: fullS27
private theorem fullC26 : Certified parent full fullS26 :=
  certCons (a := t26) (xs := fullS27)
    ⟨![[1,0,0,0,0],[1133,806,261,0,1328],[1193,704,351,0,1280],[327,205,102,0,542]],![none,none,none,none],![137,20,23,25]⟩ (by rfl) fullC27
private def fullS25 : List Block := t25 :: fullS26
private theorem fullC25 : Certified parent full fullS25 :=
  certCons (a := t25) (xs := fullS26)
    ⟨![[1133,806,261,0,1328],[1,0,0,0,0],[1193,704,351,0,1280],[971,1031,480,0,1046]],![none,none,none,none],![19,131,21,26]⟩ (by rfl) fullC26
private def fullS24 : List Block := t24 :: fullS25
private theorem fullC24 : Certified parent full fullS24 :=
  certCons (a := t24) (xs := fullS25)
    ⟨![[1,0,0,0,0],[1133,806,261,0,1328],[297,256,57,0,566],[689,550,57,0,1056]],![none,none,none,none],![148,11,28,23]⟩ (by rfl) fullC25
private def fullS23 : List Block := t23 :: fullS24
private theorem fullC23 : Certified parent full fullS23 :=
  certCons (a := t23) (xs := fullS24)
    ⟨![[1133,806,261,0,1328],[1,0,0,0,0],[297,256,57,0,566],[327,205,102,0,542]],![none,none,none,none],![10,136,26,24]⟩ (by rfl) fullC24
private def fullS22 : List Block := t22 :: fullS23
private theorem fullC22 : Certified parent full fullS22 :=
  certCons (a := t22) (xs := fullS23)
    ⟨![[1133,806,261,0,1328],[1,0,0,0,0],[267,440,75,0,394],[659,930,75,0,688]],![none,none,none,none],![3,142,27,21]⟩ (by rfl) fullC23
private def fullS21 : List Block := t21 :: fullS22
private theorem fullC21 : Certified parent full fullS21 :=
  certCons (a := t21) (xs := fullS22)
    ⟨![[1,0,0,0,0],[1133,806,261,0,1328],[267,440,75,0,394],[971,1031,480,0,1046]],![none,none,none,none],![130,2,25,22]⟩ (by rfl) fullC22
private def fullS20 : List Block := t20 :: fullS21
private theorem fullC20 : Certified parent full fullS20 :=
  certCons (a := t20) (xs := fullS21)
    ⟨![[179,86,63,0,176],[1,0,0,0,0],[1193,704,351,0,1280],[327,205,102,0,542]],![none,none,none,none],![26,129,9,19]⟩ (by rfl) fullC21
private def fullS19 : List Block := t19 :: fullS20
private theorem fullC19 : Certified parent full fullS19 :=
  certCons (a := t19) (xs := fullS20)
    ⟨![[1,0,0,0,0],[179,86,63,0,176],[1193,704,351,0,1280],[971,1031,480,0,1046]],![none,none,none,none],![123,25,18,20]⟩ (by rfl) fullC20
private def fullS18 : List Block := t18 :: fullS19
private theorem fullC18 : Certified parent full fullS18 :=
  certCons (a := t18) (xs := fullS19)
    ⟨![[1,0,0,0,0],[9,6,7,0,4],[179,86,63,0,176],[971,1031,480,0,1046]],![none,none,none,none],![75,19,1,17]⟩ (by rfl) fullC19
private def fullS17 : List Block := t17 :: fullS18
private theorem fullC17 : Certified parent full fullS17 :=
  certCons (a := t17) (xs := fullS18)
    ⟨![[9,6,7,0,4],[1,0,0,0,0],[179,86,63,0,176],[205,64,105,0,130]],![none,none,none,none],![8,74,16,18]⟩ (by rfl) fullC18
private def fullS16 : List Block := t16 :: fullS17
private theorem fullC16 : Certified parent full fullS16 :=
  certCons (a := t16) (xs := fullS17)
    ⟨![[13,2,7,0,4],[1,0,0,0,0],[9,6,7,0,4],[205,64,105,0,130]],![none,none,none,none],![17,70,7,83]⟩ (by rfl) fullC17
private def fullS15 : List Block := t15 :: fullS16
private theorem fullC15 : Certified parent full fullS15 :=
  certCons (a := t15) (xs := fullS16)
    ⟨![[1,0,0,0,0],[8,5,0,0,5],[2701,1786,261,0,2308],[689,550,57,0,1056]],![none,none,none,none],![157,28,13,14]⟩ (by rfl) fullC16
private def fullS14 : List Block := t14 :: fullS15
private theorem fullC14 : Certified parent full fullS14 :=
  certCons (a := t14) (xs := fullS15)
    ⟨![[8,5,0,0,5],[1,0,0,0,0],[2701,1786,261,0,2308],[659,930,75,0,688]],![none,none,none,none],![27,151,12,15]⟩ (by rfl) fullC15
private def fullS13 : List Block := t13 :: fullS14
private theorem fullC13 : Certified parent full fullS13 :=
  certCons (a := t13) (xs := fullS14)
    ⟨![[8,5,0,0,5],[1,0,0,0,0],[4,3,0,0,5],[689,550,57,0,1056]],![none,none,none,some ⟨⟨0,1,-1⟩,-45864⟩],![5,156,15,0]⟩ (by rfl) fullC14
private def fullS12 : List Block := t12 :: fullS13
private theorem fullC12 : Certified parent full fullS12 :=
  certCons (a := t12) (xs := fullS13)
    ⟨![[1,0,0,0,0],[8,5,0,0,5],[4,5,0,0,3],[659,930,75,0,688]],![none,none,none,some ⟨⟨0,1,-1⟩,-45864⟩],![150,0,14,0]⟩ (by rfl) fullC13
private def fullS11 : List Block := t11 :: fullS12
private theorem fullC11 : Certified parent full fullS11 :=
  certCons (a := t11) (xs := fullS12)
    ⟨![[0,0,0,0,1],[1,0,0,0,0],[297,256,57,0,566],[689,550,57,0,1056]],![none,none,none,none],![24,66,5,10]⟩ (by rfl) fullC12
private def fullS10 : List Block := t10 :: fullS11
private theorem fullC10 : Certified parent full fullS10 :=
  certCons (a := t10) (xs := fullS11)
    ⟨![[1,0,0,0,0],[0,0,0,0,1],[297,256,57,0,566],[327,205,102,0,542]],![none,none,none,none],![65,23,9,11]⟩ (by rfl) fullC11
private def fullS9 : List Block := t9 :: fullS10
private theorem fullC9 : Certified parent full fullS9 :=
  certCons (a := t9) (xs := fullS10)
    ⟨![[0,0,0,0,1],[1,0,0,0,0],[179,86,63,0,176],[327,205,102,0,542]],![none,none,none,none],![20,59,10,8]⟩ (by rfl) fullC10
private def fullS8 : List Block := t8 :: fullS9
private theorem fullC8 : Certified parent full fullS8 :=
  certCons (a := t8) (xs := fullS9)
    ⟨![[1,0,0,0,0],[0,0,0,0,1],[179,86,63,0,176],[205,64,105,0,130]],![none,none,none,none],![60,17,7,9]⟩ (by rfl) fullC9
private def fullS7 : List Block := t7 :: fullS8
private theorem fullC7 : Certified parent full fullS7 :=
  certCons (a := t7) (xs := fullS8)
    ⟨![[0,0,0,0,1],[1,0,0,0,0],[13,2,7,0,4],[205,64,105,0,130]],![none,none,none,none],![16,45,8,6]⟩ (by rfl) fullC8
private def fullS6 : List Block := t6 :: fullS7
private theorem fullC6 : Certified parent full fullS6 :=
  certCons (a := t6) (xs := fullS7)
    ⟨![[1,0,0,0,0],[0,0,0,0,1],[13,2,7,0,4],[2,9,0,11,4]],![none,none,none,none],![44,89,4,7]⟩ (by rfl) fullC7
private def fullS5 : List Block := t5 :: fullS6
private theorem fullC5 : Certified parent full fullS5 :=
  certCons (a := t5) (xs := fullS6)
    ⟨![[1,0,0,0,0],[0,0,0,0,1],[4,3,0,0,5],[689,550,57,0,1056]],![none,none,none,some ⟨⟨0,1,-1⟩,-45864⟩],![53,13,11,0]⟩ (by rfl) fullC6
private def fullS4 : List Block := t4 :: fullS5
private theorem fullC4 : Certified parent full fullS4 :=
  certCons (a := t4) (xs := fullS5)
    ⟨![[1,0,0,0,0],[0,0,0,1,0],[0,0,0,0,1],[2,9,0,11,4]],![none,none,none,some ⟨⟨1,0,-1⟩,-45864⟩],![39,6,88,0]⟩ (by rfl) fullC5
private def fullS3 : List Block := t3 :: fullS4
private theorem fullC3 : Certified parent full fullS3 :=
  certCons (a := t3) (xs := fullS4)
    ⟨![[1,0,0,0,0],[0,1,0,0,0],[267,440,75,0,394],[659,930,75,0,688]],![none,none,none,none],![37,22,0,2]⟩ (by rfl) fullC4
private def fullS2 : List Block := t2 :: fullS3
private theorem fullC2 : Certified parent full fullS2 :=
  certCons (a := t2) (xs := fullS3)
    ⟨![[0,1,0,0,0],[1,0,0,0,0],[267,440,75,0,394],[971,1031,480,0,1046]],![none,none,none,none],![21,36,1,3]⟩ (by rfl) fullC3
private def fullS1 : List Block := t1 :: fullS2
private theorem fullC1 : Certified parent full fullS1 :=
  certCons (a := t1) (xs := fullS2)
    ⟨![[1,0,0,0,0],[0,1,0,0,0],[9,6,7,0,4],[971,1031,480,0,1046]],![none,none,none,none],![35,18,2,82]⟩ (by rfl) fullC2
private def fullS0 : List Block := t0 :: fullS1
private theorem fullC0 : Certified parent full fullS0 :=
  certCons (a := t0) (xs := fullS1)
    ⟨![[0,1,0,0,0],[1,0,0,0,0],[4,5,0,0,3],[659,930,75,0,688]],![none,none,none,some ⟨⟨0,1,-1⟩,-45864⟩],![12,33,3,0]⟩ (by rfl) fullC1

theorem full_cert : Certified parent full full := fullC0

private def cone0S101 : List Block := t101 :: []
private theorem cone0C101 : Certified band0 cone0 cone0S101 :=
  certCons (a := t101) (xs := [])
    ⟨![[11,0,13,0,24,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]],![some ⟨⟨0,0,-1⟩,-7644⟩,none,none,none],![0,12,14,18]⟩ (by rfl) certNil
private def cone0S100 : List Block := t100 :: cone0S101
private theorem cone0C100 : Certified band0 cone0 cone0S100 :=
  certCons (a := t100) (xs := cone0S101)
    ⟨![[11,0,13,0,24,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0]],![some ⟨⟨0,0,-1⟩,-7644⟩,none,none,none],![0,10,19,8]⟩ (by rfl) cone0C101
private def cone0S99 : List Block := t99 :: cone0S100
private theorem cone0C99 : Certified band0 cone0 cone0S99 :=
  certCons (a := t99) (xs := cone0S100)
    ⟨![[11,0,13,0,24,0,0,0],[1,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,1,0,0,0,0,0]],![some ⟨⟨0,0,1⟩,0⟩,none,none,none],![0,4,16,6]⟩ (by rfl) cone0C100
private def cone0S98 : List Block := t98 :: cone0S99
private theorem cone0C98 : Certified band0 cone0 cone0S98 :=
  certCons (a := t98) (xs := cone0S99)
    ⟨![[11,0,13,0,24,0,0,0],[1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,1,0,0,0,0,0,0]],![some ⟨⟨0,0,1⟩,0⟩,none,none,none],![0,2,0,17]⟩ (by rfl) cone0C99
private def cone0S97 : List Block := t97 :: cone0S98
private theorem cone0C97 : Certified band0 cone0 cone0S97 :=
  certCons (a := t97) (xs := cone0S98)
    ⟨![[11,0,13,0,24,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,1,0,0,0,12],[1,0,0,0,12,0,0,0]],![some ⟨⟨2,0,-11⟩,-91728⟩,none,none,none],![0,7,9,14]⟩ (by rfl) cone0C98
private def cone0S96 : List Block := t96 :: cone0S97
private theorem cone0C96 : Certified band0 cone0 cone0S96 :=
  certCons (a := t96) (xs := cone0S97)
    ⟨![[11,0,13,0,24,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,0,0,1],[0,0,0,1,0,0,0,12]],![some ⟨⟨2,0,-11⟩,-91728⟩,none,none,none],![0,12,15,19]⟩ (by rfl) cone0C97
private def cone0S95 : List Block := t95 :: cone0S96
private theorem cone0C95 : Certified band0 cone0 cone0S95 :=
  certCons (a := t95) (xs := cone0S96)
    ⟨![[11,0,13,0,24,0,0,0],[0,0,0,0,0,0,1,0],[0,0,1,0,0,0,12,0],[0,0,0,1,0,0,0,12]],![some ⟨⟨0,-2,-13⟩,-91728⟩,none,none,none],![0,5,12,11]⟩ (by rfl) cone0C96
private def cone0S94 : List Block := t94 :: cone0S95
private theorem cone0C94 : Certified band0 cone0 cone0S94 :=
  certCons (a := t94) (xs := cone0S95)
    ⟨![[11,0,13,0,24,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,1,0,0,0,12],[0,0,0,0,0,0,0,1]],![some ⟨⟨0,-2,-13⟩,-91728⟩,none,none,none],![0,14,19,13]⟩ (by rfl) cone0C95
private def cone0S93 : List Block := t93 :: cone0S94
private theorem cone0C93 : Certified band0 cone0 cone0S93 :=
  certCons (a := t93) (xs := cone0S94)
    ⟨![[11,0,13,0,24,0,0,0],[0,0,0,0,0,0,1,0],[0,1,0,0,0,12,0,0],[0,0,1,0,0,0,12,0]],![some ⟨⟨-2,0,-11⟩,-91728⟩,none,none,none],![0,3,13,10]⟩ (by rfl) cone0C94
private def cone0S92 : List Block := t92 :: cone0S93
private theorem cone0C92 : Certified band0 cone0 cone0S92 :=
  certCons (a := t92) (xs := cone0S93)
    ⟨![[11,0,13,0,24,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,1,0,0],[0,1,0,0,0,12,0,0]],![some ⟨⟨-2,0,-11⟩,-91728⟩,none,none,none],![0,8,11,18]⟩ (by rfl) cone0C93
private def cone0S91 : List Block := t91 :: cone0S92
private theorem cone0C91 : Certified band0 cone0 cone0S91 :=
  certCons (a := t91) (xs := cone0S92)
    ⟨![[11,0,13,0,24,0,0,0],[0,0,0,0,1,0,0,0],[1,0,0,0,12,0,0,0],[0,1,0,0,0,12,0,0]],![some ⟨⟨0,2,-9⟩,-91728⟩,none,none,none],![0,1,8,15]⟩ (by rfl) cone0C92
private def cone0S90 : List Block := t90 :: cone0S91
private theorem cone0C90 : Certified band0 cone0 cone0S90 :=
  certCons (a := t90) (xs := cone0S91)
    ⟨![[11,0,13,0,24,0,0,0],[0,0,0,0,1,0,0,0],[0,1,0,0,0,12,0,0],[0,0,0,0,0,1,0,0]],![some ⟨⟨0,2,-9⟩,-91728⟩,none,none,none],![0,10,18,9]⟩ (by rfl) cone0C91
private def cone0S89 : List Block := t89 :: cone0S90
private theorem cone0C89 : Certified band0 cone0 cone0S89 :=
  certCons (a := t89) (xs := cone0S90)
    ⟨![[11,0,13,0,24,0,0,0],[1,0,0,0,0,0,0,0],[1,0,0,0,12,0,0,0],[0,0,0,1,0,0,0,12]],![some ⟨⟨2,0,-11⟩,-91728⟩,none,none,none],![0,15,6,1]⟩ (by rfl) cone0C90
private def cone0S88 : List Block := t88 :: cone0S89
private theorem cone0C88 : Certified band0 cone0 cone0S88 :=
  certCons (a := t88) (xs := cone0S89)
    ⟨![[11,0,13,0,24,0,0,0],[1,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,12],[0,0,0,1,0,0,0,0]],![some ⟨⟨2,0,-11⟩,-91728⟩,none,none,none],![0,4,17,7]⟩ (by rfl) cone0C89
private def cone0S87 : List Block := t87 :: cone0S88
private theorem cone0C87 : Certified band0 cone0 cone0S87 :=
  certCons (a := t87) (xs := cone0S88)
    ⟨![[11,0,13,0,24,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,12],[0,0,1,0,0,0,12,0]],![some ⟨⟨0,-2,-13⟩,-91728⟩,none,none,none],![0,13,3,4]⟩ (by rfl) cone0C88
private def cone0S86 : List Block := t86 :: cone0S87
private theorem cone0C86 : Certified band0 cone0 cone0S86 :=
  certCons (a := t86) (xs := cone0S87)
    ⟨![[11,0,13,0,24,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,1,0,0,0,12]],![some ⟨⟨0,-2,-13⟩,-91728⟩,none,none,none],![0,6,5,17]⟩ (by rfl) cone0C87
private def cone0S85 : List Block := t85 :: cone0S86
private theorem cone0C85 : Certified band0 cone0 cone0S85 :=
  certCons (a := t85) (xs := cone0S86)
    ⟨![[11,0,13,0,24,0,0,0],[0,0,1,0,0,0,0,0],[0,0,1,0,0,0,12,0],[0,1,0,0,0,12,0,0]],![some ⟨⟨-2,0,-11⟩,-91728⟩,none,none,none],![0,11,2,5]⟩ (by rfl) cone0C86
private def cone0S84 : List Block := t84 :: cone0S85
private theorem cone0C84 : Certified band0 cone0 cone0S84 :=
  certCons (a := t84) (xs := cone0S85)
    ⟨![[11,0,13,0,24,0,0,0],[0,0,1,0,0,0,0,0],[0,1,0,0,0,12,0,0],[0,1,0,0,0,0,0,0]],![some ⟨⟨-2,0,-11⟩,-91728⟩,none,none,none],![0,0,16,3]⟩ (by rfl) cone0C85
private def cone0S83 : List Block := t83 :: cone0S84
private theorem cone0C83 : Certified band0 cone0 cone0S83 :=
  certCons (a := t83) (xs := cone0S84)
    ⟨![[11,0,13,0,24,0,0,0],[1,0,0,0,0,0,0,0],[0,1,0,0,0,12,0,0],[1,0,0,0,12,0,0,0]],![some ⟨⟨0,2,-9⟩,-91728⟩,none,none,none],![0,9,7,0]⟩ (by rfl) cone0C84
private def cone0S82 : List Block := t82 :: cone0S83
private theorem cone0C82 : Certified band0 cone0 cone0S82 :=
  certCons (a := t82) (xs := cone0S83)
    ⟨![[11,0,13,0,24,0,0,0],[1,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0],[0,1,0,0,0,12,0,0]],![some ⟨⟨0,2,-9⟩,-91728⟩,none,none,none],![0,2,1,16]⟩ (by rfl) cone0C83

theorem cone0_cert : Certified band0 cone0 cone0 := cone0C82

private def cone1S121 : List Block := t121 :: []
private theorem cone1C121 : Certified band1 cone1 cone1S121 :=
  certCons (a := t121) (xs := [])
    ⟨![[0,0,1,0,1,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]],![some ⟨⟨-23,23,-20⟩,-680316⟩,none,none,none],![0,12,14,18]⟩ (by rfl) certNil
private def cone1S120 : List Block := t120 :: cone1S121
private theorem cone1C120 : Certified band1 cone1 cone1S120 :=
  certCons (a := t120) (xs := cone1S121)
    ⟨![[0,0,1,0,1,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0]],![some ⟨⟨-23,23,-20⟩,-680316⟩,none,none,none],![0,10,19,8]⟩ (by rfl) cone1C121
private def cone1S119 : List Block := t119 :: cone1S120
private theorem cone1C119 : Certified band1 cone1 cone1S119 :=
  certCons (a := t119) (xs := cone1S120)
    ⟨![[0,0,1,0,1,0,0,0],[1,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,1,0,0,0,0,0]],![some ⟨⟨0,0,1⟩,7644⟩,none,none,none],![0,4,16,6]⟩ (by rfl) cone1C120
private def cone1S118 : List Block := t118 :: cone1S119
private theorem cone1C118 : Certified band1 cone1 cone1S118 :=
  certCons (a := t118) (xs := cone1S119)
    ⟨![[0,0,1,0,1,0,0,0],[1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,1,0,0,0,0,0,0]],![some ⟨⟨0,0,1⟩,7644⟩,none,none,none],![0,2,0,17]⟩ (by rfl) cone1C119
private def cone1S117 : List Block := t117 :: cone1S118
private theorem cone1C117 : Certified band1 cone1 cone1S117 :=
  certCons (a := t117) (xs := cone1S118)
    ⟨![[0,0,1,0,1,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,1,0,0,0,1],[1,0,0,0,1,0,0,0]],![some ⟨⟨23,0,-3⟩,-110838⟩,none,none,none],![0,7,9,14]⟩ (by rfl) cone1C118
private def cone1S116 : List Block := t116 :: cone1S117
private theorem cone1C116 : Certified band1 cone1 cone1S116 :=
  certCons (a := t116) (xs := cone1S117)
    ⟨![[0,0,1,0,1,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,0,0,1],[0,0,0,1,0,0,0,1]],![some ⟨⟨23,0,-3⟩,-110838⟩,none,none,none],![0,12,15,19]⟩ (by rfl) cone1C117
private def cone1S115 : List Block := t115 :: cone1S116
private theorem cone1C115 : Certified band1 cone1 cone1S115 :=
  certCons (a := t115) (xs := cone1S116)
    ⟨![[0,0,1,0,1,0,0,0],[0,0,0,0,0,0,1,0],[0,0,1,0,0,0,1,0],[0,0,0,1,0,0,0,1]],![some ⟨⟨0,-23,-19⟩,-57330⟩,none,none,none],![0,5,12,11]⟩ (by rfl) cone1C116
private def cone1S114 : List Block := t114 :: cone1S115
private theorem cone1C114 : Certified band1 cone1 cone1S114 :=
  certCons (a := t114) (xs := cone1S115)
    ⟨![[0,0,1,0,1,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,1,0,0,0,1],[0,0,0,0,0,0,0,1]],![some ⟨⟨0,-23,-19⟩,-57330⟩,none,none,none],![0,14,19,13]⟩ (by rfl) cone1C115
private def cone1S113 : List Block := t113 :: cone1S114
private theorem cone1C113 : Certified band1 cone1 cone1S113 :=
  certCons (a := t113) (xs := cone1S114)
    ⟨![[0,0,1,0,1,0,0,0],[0,0,0,0,0,0,1,0],[0,1,0,0,0,1,0,0],[0,0,1,0,0,0,1,0]],![some ⟨⟨-23,0,3⟩,-64974⟩,none,none,none],![0,3,13,10]⟩ (by rfl) cone1C114
private def cone1S112 : List Block := t112 :: cone1S113
private theorem cone1C112 : Certified band1 cone1 cone1S112 :=
  certCons (a := t112) (xs := cone1S113)
    ⟨![[0,0,1,0,1,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,1,0,0],[0,1,0,0,0,1,0,0]],![some ⟨⟨-23,0,3⟩,-64974⟩,none,none,none],![0,8,11,18]⟩ (by rfl) cone1C113
private def cone1S111 : List Block := t111 :: cone1S112
private theorem cone1C111 : Certified band1 cone1 cone1S111 :=
  certCons (a := t111) (xs := cone1S112)
    ⟨![[0,0,1,0,1,0,0,0],[0,0,0,0,1,0,0,0],[1,0,0,0,1,0,0,0],[0,1,0,0,0,1,0,0]],![some ⟨⟨0,23,19⟩,-118482⟩,none,none,none],![0,1,8,15]⟩ (by rfl) cone1C112
private def cone1S110 : List Block := t110 :: cone1S111
private theorem cone1C110 : Certified band1 cone1 cone1S110 :=
  certCons (a := t110) (xs := cone1S111)
    ⟨![[0,0,1,0,1,0,0,0],[0,0,0,0,1,0,0,0],[0,1,0,0,0,1,0,0],[0,0,0,0,0,1,0,0]],![some ⟨⟨0,23,19⟩,-118482⟩,none,none,none],![0,10,18,9]⟩ (by rfl) cone1C111
private def cone1S109 : List Block := t109 :: cone1S110
private theorem cone1C109 : Certified band1 cone1 cone1S109 :=
  certCons (a := t109) (xs := cone1S110)
    ⟨![[0,0,1,0,1,0,0,0],[1,0,0,0,0,0,0,0],[1,0,0,0,1,0,0,0],[0,0,0,1,0,0,0,1]],![some ⟨⟨23,0,-3⟩,-110838⟩,none,none,none],![0,15,6,1]⟩ (by rfl) cone1C110
private def cone1S108 : List Block := t108 :: cone1S109
private theorem cone1C108 : Certified band1 cone1 cone1S108 :=
  certCons (a := t108) (xs := cone1S109)
    ⟨![[0,0,1,0,1,0,0,0],[1,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,1],[0,0,0,1,0,0,0,0]],![some ⟨⟨23,0,-3⟩,-110838⟩,none,none,none],![0,4,17,7]⟩ (by rfl) cone1C109
private def cone1S107 : List Block := t107 :: cone1S108
private theorem cone1C107 : Certified band1 cone1 cone1S107 :=
  certCons (a := t107) (xs := cone1S108)
    ⟨![[0,0,1,0,1,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,1],[0,0,1,0,0,0,1,0]],![some ⟨⟨0,-23,-19⟩,-57330⟩,none,none,none],![0,13,3,4]⟩ (by rfl) cone1C108
private def cone1S106 : List Block := t106 :: cone1S107
private theorem cone1C106 : Certified band1 cone1 cone1S106 :=
  certCons (a := t106) (xs := cone1S107)
    ⟨![[0,0,1,0,1,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,1,0,0,0,1]],![some ⟨⟨0,-23,-19⟩,-57330⟩,none,none,none],![0,6,5,17]⟩ (by rfl) cone1C107
private def cone1S105 : List Block := t105 :: cone1S106
private theorem cone1C105 : Certified band1 cone1 cone1S105 :=
  certCons (a := t105) (xs := cone1S106)
    ⟨![[0,0,1,0,1,0,0,0],[0,0,1,0,0,0,0,0],[0,0,1,0,0,0,1,0],[0,1,0,0,0,1,0,0]],![some ⟨⟨-23,0,3⟩,-64974⟩,none,none,none],![0,11,2,5]⟩ (by rfl) cone1C106
private def cone1S104 : List Block := t104 :: cone1S105
private theorem cone1C104 : Certified band1 cone1 cone1S104 :=
  certCons (a := t104) (xs := cone1S105)
    ⟨![[0,0,1,0,1,0,0,0],[0,0,1,0,0,0,0,0],[0,1,0,0,0,1,0,0],[0,1,0,0,0,0,0,0]],![some ⟨⟨-23,0,3⟩,-64974⟩,none,none,none],![0,0,16,3]⟩ (by rfl) cone1C105
private def cone1S103 : List Block := t103 :: cone1S104
private theorem cone1C103 : Certified band1 cone1 cone1S103 :=
  certCons (a := t103) (xs := cone1S104)
    ⟨![[0,0,1,0,1,0,0,0],[1,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0],[1,0,0,0,1,0,0,0]],![some ⟨⟨0,23,19⟩,-118482⟩,none,none,none],![0,9,7,0]⟩ (by rfl) cone1C104
private def cone1S102 : List Block := t102 :: cone1S103
private theorem cone1C102 : Certified band1 cone1 cone1S102 :=
  certCons (a := t102) (xs := cone1S103)
    ⟨![[0,0,1,0,1,0,0,0],[1,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0],[0,1,0,0,0,1,0,0]],![some ⟨⟨0,23,19⟩,-118482⟩,none,none,none],![0,2,1,16]⟩ (by rfl) cone1C103

theorem cone1_cert : Certified band1 cone1 cone1 := cone1C102

private def cone2S141 : List Block := t141 :: []
private theorem cone2C141 : Certified band2 cone2 cone2S141 :=
  certCons (a := t141) (xs := [])
    ⟨![[20,0,7,0,0,0,13,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]],![some ⟨⟨45,269,-152⟩,-8530704⟩,none,none,none],![0,12,14,18]⟩ (by rfl) certNil
private def cone2S140 : List Block := t140 :: cone2S141
private theorem cone2C140 : Certified band2 cone2 cone2S140 :=
  certCons (a := t140) (xs := cone2S141)
    ⟨![[20,0,7,0,0,0,13,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0]],![some ⟨⟨45,269,-152⟩,-8530704⟩,none,none,none],![0,10,19,8]⟩ (by rfl) cone2C141
private def cone2S139 : List Block := t139 :: cone2S140
private theorem cone2C139 : Certified band2 cone2 cone2S139 :=
  certCons (a := t139) (xs := cone2S140)
    ⟨![[20,0,7,0,0,0,13,0],[1,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,1,0,0,0,0,0]],![some ⟨⟨23,-23,20⟩,680316⟩,none,none,none],![0,4,16,6]⟩ (by rfl) cone2C140
private def cone2S138 : List Block := t138 :: cone2S139
private theorem cone2C138 : Certified band2 cone2 cone2S138 :=
  certCons (a := t138) (xs := cone2S139)
    ⟨![[20,0,7,0,0,0,13,0],[1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,1,0,0,0,0,0,0]],![some ⟨⟨23,-23,20⟩,680316⟩,none,none,none],![0,2,0,17]⟩ (by rfl) cone2C139
private def cone2S137 : List Block := t137 :: cone2S138
private theorem cone2C137 : Certified band2 cone2 cone2S137 :=
  certCons (a := t137) (xs := cone2S138)
    ⟨![[20,0,7,0,0,0,13,0],[0,0,0,0,1,0,0,0],[0,0,0,1,0,0,0,1],[1,0,0,0,1,0,0,0]],![some ⟨⟨115,42,-57⟩,-1998906⟩,none,none,none],![0,7,9,14]⟩ (by rfl) cone2C138
private def cone2S136 : List Block := t136 :: cone2S137
private theorem cone2C136 : Certified band2 cone2 cone2S136 :=
  certCons (a := t136) (xs := cone2S137)
    ⟨![[20,0,7,0,0,0,13,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,0,0,1],[0,0,0,1,0,0,0,1]],![some ⟨⟨115,42,-57⟩,-1998906⟩,none,none,none],![0,12,15,19]⟩ (by rfl) cone2C137
private def cone2S135 : List Block := t135 :: cone2S136
private theorem cone2C135 : Certified band2 cone2 cone2S135 :=
  certCons (a := t135) (xs := cone2S136)
    ⟨![[20,0,7,0,0,0,13,0],[0,0,0,0,0,0,1,0],[0,0,1,0,0,0,1,0],[0,0,0,1,0,0,0,1]],![some ⟨⟨-59,-98,-181⟩,-2136498⟩,none,none,none],![0,5,12,11]⟩ (by rfl) cone2C136
private def cone2S134 : List Block := t134 :: cone2S135
private theorem cone2C134 : Certified band2 cone2 cone2S134 :=
  certCons (a := t134) (xs := cone2S135)
    ⟨![[20,0,7,0,0,0,13,0],[0,0,0,0,0,0,1,0],[0,0,0,1,0,0,0,1],[0,0,0,0,0,0,0,1]],![some ⟨⟨-59,-98,-181⟩,-2136498⟩,none,none,none],![0,14,19,13]⟩ (by rfl) cone2C135
private def cone2S133 : List Block := t133 :: cone2S134
private theorem cone2C133 : Certified band2 cone2 cone2S133 :=
  certCons (a := t133) (xs := cone2S134)
    ⟨![[20,0,7,0,0,0,13,0],[0,0,0,0,0,0,1,0],[0,1,0,0,0,1,0,0],[0,0,1,0,0,0,1,0]],![some ⟨⟨-115,-42,57⟩,798798⟩,none,none,none],![0,3,13,10]⟩ (by rfl) cone2C134
private def cone2S132 : List Block := t132 :: cone2S133
private theorem cone2C132 : Certified band2 cone2 cone2S132 :=
  certCons (a := t132) (xs := cone2S133)
    ⟨![[20,0,7,0,0,0,13,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,1,0,0],[0,1,0,0,0,1,0,0]],![some ⟨⟨-115,-42,57⟩,798798⟩,none,none,none],![0,8,11,18]⟩ (by rfl) cone2C133
private def cone2S131 : List Block := t131 :: cone2S132
private theorem cone2C131 : Certified band2 cone2 cone2S131 :=
  certCons (a := t131) (xs := cone2S132)
    ⟨![[20,0,7,0,0,0,13,0],[0,0,0,0,1,0,0,0],[1,0,0,0,1,0,0,0],[0,1,0,0,0,1,0,0]],![some ⟨⟨59,98,181⟩,936390⟩,none,none,none],![0,1,8,15]⟩ (by rfl) cone2C132
private def cone2S130 : List Block := t130 :: cone2S131
private theorem cone2C130 : Certified band2 cone2 cone2S130 :=
  certCons (a := t130) (xs := cone2S131)
    ⟨![[20,0,7,0,0,0,13,0],[0,0,0,0,1,0,0,0],[0,1,0,0,0,1,0,0],[0,0,0,0,0,1,0,0]],![some ⟨⟨59,98,181⟩,936390⟩,none,none,none],![0,10,18,9]⟩ (by rfl) cone2C131
private def cone2S129 : List Block := t129 :: cone2S130
private theorem cone2C129 : Certified band2 cone2 cone2S129 :=
  certCons (a := t129) (xs := cone2S130)
    ⟨![[20,0,7,0,0,0,13,0],[1,0,0,0,0,0,0,0],[1,0,0,0,1,0,0,0],[0,0,0,1,0,0,0,1]],![some ⟨⟨115,42,-57⟩,-1998906⟩,none,none,none],![0,15,6,1]⟩ (by rfl) cone2C130
private def cone2S128 : List Block := t128 :: cone2S129
private theorem cone2C128 : Certified band2 cone2 cone2S128 :=
  certCons (a := t128) (xs := cone2S129)
    ⟨![[20,0,7,0,0,0,13,0],[1,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,1],[0,0,0,1,0,0,0,0]],![some ⟨⟨115,42,-57⟩,-1998906⟩,none,none,none],![0,4,17,7]⟩ (by rfl) cone2C129
private def cone2S127 : List Block := t127 :: cone2S128
private theorem cone2C127 : Certified band2 cone2 cone2S127 :=
  certCons (a := t127) (xs := cone2S128)
    ⟨![[20,0,7,0,0,0,13,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,1],[0,0,1,0,0,0,1,0]],![some ⟨⟨-59,-98,-181⟩,-2136498⟩,none,none,none],![0,13,3,4]⟩ (by rfl) cone2C128
private def cone2S126 : List Block := t126 :: cone2S127
private theorem cone2C126 : Certified band2 cone2 cone2S126 :=
  certCons (a := t126) (xs := cone2S127)
    ⟨![[20,0,7,0,0,0,13,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,1,0,0,0,1]],![some ⟨⟨-59,-98,-181⟩,-2136498⟩,none,none,none],![0,6,5,17]⟩ (by rfl) cone2C127
private def cone2S125 : List Block := t125 :: cone2S126
private theorem cone2C125 : Certified band2 cone2 cone2S125 :=
  certCons (a := t125) (xs := cone2S126)
    ⟨![[20,0,7,0,0,0,13,0],[0,0,1,0,0,0,0,0],[0,0,1,0,0,0,1,0],[0,1,0,0,0,1,0,0]],![some ⟨⟨-115,-42,57⟩,798798⟩,none,none,none],![0,11,2,5]⟩ (by rfl) cone2C126
private def cone2S124 : List Block := t124 :: cone2S125
private theorem cone2C124 : Certified band2 cone2 cone2S124 :=
  certCons (a := t124) (xs := cone2S125)
    ⟨![[20,0,7,0,0,0,13,0],[0,0,1,0,0,0,0,0],[0,1,0,0,0,1,0,0],[0,1,0,0,0,0,0,0]],![some ⟨⟨-115,-42,57⟩,798798⟩,none,none,none],![0,0,16,3]⟩ (by rfl) cone2C125
private def cone2S123 : List Block := t123 :: cone2S124
private theorem cone2C123 : Certified band2 cone2 cone2S123 :=
  certCons (a := t123) (xs := cone2S124)
    ⟨![[20,0,7,0,0,0,13,0],[1,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0],[1,0,0,0,1,0,0,0]],![some ⟨⟨59,98,181⟩,936390⟩,none,none,none],![0,9,7,0]⟩ (by rfl) cone2C124
private def cone2S122 : List Block := t122 :: cone2S123
private theorem cone2C122 : Certified band2 cone2 cone2S122 :=
  certCons (a := t122) (xs := cone2S123)
    ⟨![[20,0,7,0,0,0,13,0],[1,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0],[0,1,0,0,0,1,0,0]],![some ⟨⟨59,98,181⟩,936390⟩,none,none,none],![0,2,1,16]⟩ (by rfl) cone2C123

theorem cone2_cert : Certified band2 cone2 cone2 := cone2C122

private def cone3S161 : List Block := t161 :: []
private theorem cone3C161 : Certified band3 cone3 cone3S161 :=
  certCons (a := t161) (xs := [])
    ⟨![[7,0,29,0,22,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]],![some ⟨⟨0,1,-1⟩,-45864⟩,none,none,none],![0,12,14,18]⟩ (by rfl) certNil
private def cone3S160 : List Block := t160 :: cone3S161
private theorem cone3C160 : Certified band3 cone3 cone3S160 :=
  certCons (a := t160) (xs := cone3S161)
    ⟨![[7,0,29,0,22,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0]],![some ⟨⟨0,1,-1⟩,-45864⟩,none,none,none],![0,10,19,8]⟩ (by rfl) cone3C161
private def cone3S159 : List Block := t159 :: cone3S160
private theorem cone3C159 : Certified band3 cone3 cone3S159 :=
  certCons (a := t159) (xs := cone3S160)
    ⟨![[7,0,29,0,22,0,0,0],[1,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,1,0,0,0,0,0]],![some ⟨⟨-45,-269,152⟩,8530704⟩,none,none,none],![0,4,16,6]⟩ (by rfl) cone3C160
private def cone3S158 : List Block := t158 :: cone3S159
private theorem cone3C158 : Certified band3 cone3 cone3S158 :=
  certCons (a := t158) (xs := cone3S159)
    ⟨![[7,0,29,0,22,0,0,0],[1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,1,0,0,0,0,0,0]],![some ⟨⟨-45,-269,152⟩,8530704⟩,none,none,none],![0,2,0,17]⟩ (by rfl) cone3C159
private def cone3S157 : List Block := t157 :: cone3S158
private theorem cone3C157 : Certified band3 cone3 cone3S157 :=
  certCons (a := t157) (xs := cone3S158)
    ⟨![[7,0,29,0,22,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,1,0,0,0,1],[1,0,0,0,1,0,0,0]],![some ⟨⟨5,-3,0⟩,61152⟩,none,none,none],![0,7,9,14]⟩ (by rfl) cone3C158
private def cone3S156 : List Block := t156 :: cone3S157
private theorem cone3C156 : Certified band3 cone3 cone3S156 :=
  certCons (a := t156) (xs := cone3S157)
    ⟨![[7,0,29,0,22,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,0,0,1],[0,0,0,1,0,0,0,1]],![some ⟨⟨5,-3,0⟩,61152⟩,none,none,none],![0,12,15,19]⟩ (by rfl) cone3C157
private def cone3S155 : List Block := t155 :: cone3S156
private theorem cone3C155 : Certified band3 cone3 cone3S155 :=
  certCons (a := t155) (xs := cone3S156)
    ⟨![[7,0,29,0,22,0,0,0],[0,0,0,0,0,0,1,0],[0,0,1,0,0,0,1,0],[0,0,0,1,0,0,0,1]],![some ⟨⟨-1,7,-16⟩,-489216⟩,none,none,none],![0,5,12,11]⟩ (by rfl) cone3C156
private def cone3S154 : List Block := t154 :: cone3S155
private theorem cone3C154 : Certified band3 cone3 cone3S154 :=
  certCons (a := t154) (xs := cone3S155)
    ⟨![[7,0,29,0,22,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,1,0,0,0,1],[0,0,0,0,0,0,0,1]],![some ⟨⟨-1,7,-16⟩,-489216⟩,none,none,none],![0,14,19,13]⟩ (by rfl) cone3C155
private def cone3S153 : List Block := t153 :: cone3S154
private theorem cone3C153 : Certified band3 cone3 cone3S153 :=
  certCons (a := t153) (xs := cone3S154)
    ⟨![[7,0,29,0,22,0,0,0],[0,0,0,0,0,0,1,0],[0,1,0,0,0,1,0,0],[0,0,1,0,0,0,1,0]],![some ⟨⟨-5,3,0⟩,-122304⟩,none,none,none],![0,3,13,10]⟩ (by rfl) cone3C154
private def cone3S152 : List Block := t152 :: cone3S153
private theorem cone3C152 : Certified band3 cone3 cone3S152 :=
  certCons (a := t152) (xs := cone3S153)
    ⟨![[7,0,29,0,22,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,1,0,0],[0,1,0,0,0,1,0,0]],![some ⟨⟨-5,3,0⟩,-122304⟩,none,none,none],![0,8,11,18]⟩ (by rfl) cone3C153
private def cone3S151 : List Block := t151 :: cone3S152
private theorem cone3C151 : Certified band3 cone3 cone3S151 :=
  certCons (a := t151) (xs := cone3S152)
    ⟨![[7,0,29,0,22,0,0,0],[0,0,0,0,1,0,0,0],[1,0,0,0,1,0,0,0],[0,1,0,0,0,1,0,0]],![some ⟨⟨1,-7,16⟩,428064⟩,none,none,none],![0,1,8,15]⟩ (by rfl) cone3C152
private def cone3S150 : List Block := t150 :: cone3S151
private theorem cone3C150 : Certified band3 cone3 cone3S150 :=
  certCons (a := t150) (xs := cone3S151)
    ⟨![[7,0,29,0,22,0,0,0],[0,0,0,0,1,0,0,0],[0,1,0,0,0,1,0,0],[0,0,0,0,0,1,0,0]],![some ⟨⟨1,-7,16⟩,428064⟩,none,none,none],![0,10,18,9]⟩ (by rfl) cone3C151
private def cone3S149 : List Block := t149 :: cone3S150
private theorem cone3C149 : Certified band3 cone3 cone3S149 :=
  certCons (a := t149) (xs := cone3S150)
    ⟨![[7,0,29,0,22,0,0,0],[1,0,0,0,0,0,0,0],[1,0,0,0,1,0,0,0],[0,0,0,1,0,0,0,1]],![some ⟨⟨5,-3,0⟩,61152⟩,none,none,none],![0,15,6,1]⟩ (by rfl) cone3C150
private def cone3S148 : List Block := t148 :: cone3S149
private theorem cone3C148 : Certified band3 cone3 cone3S148 :=
  certCons (a := t148) (xs := cone3S149)
    ⟨![[7,0,29,0,22,0,0,0],[1,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,1],[0,0,0,1,0,0,0,0]],![some ⟨⟨5,-3,0⟩,61152⟩,none,none,none],![0,4,17,7]⟩ (by rfl) cone3C149
private def cone3S147 : List Block := t147 :: cone3S148
private theorem cone3C147 : Certified band3 cone3 cone3S147 :=
  certCons (a := t147) (xs := cone3S148)
    ⟨![[7,0,29,0,22,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,1],[0,0,1,0,0,0,1,0]],![some ⟨⟨-1,7,-16⟩,-489216⟩,none,none,none],![0,13,3,4]⟩ (by rfl) cone3C148
private def cone3S146 : List Block := t146 :: cone3S147
private theorem cone3C146 : Certified band3 cone3 cone3S146 :=
  certCons (a := t146) (xs := cone3S147)
    ⟨![[7,0,29,0,22,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,1,0,0,0,1]],![some ⟨⟨-1,7,-16⟩,-489216⟩,none,none,none],![0,6,5,17]⟩ (by rfl) cone3C147
private def cone3S145 : List Block := t145 :: cone3S146
private theorem cone3C145 : Certified band3 cone3 cone3S145 :=
  certCons (a := t145) (xs := cone3S146)
    ⟨![[7,0,29,0,22,0,0,0],[0,0,1,0,0,0,0,0],[0,0,1,0,0,0,1,0],[0,1,0,0,0,1,0,0]],![some ⟨⟨-5,3,0⟩,-122304⟩,none,none,none],![0,11,2,5]⟩ (by rfl) cone3C146
private def cone3S144 : List Block := t144 :: cone3S145
private theorem cone3C144 : Certified band3 cone3 cone3S144 :=
  certCons (a := t144) (xs := cone3S145)
    ⟨![[7,0,29,0,22,0,0,0],[0,0,1,0,0,0,0,0],[0,1,0,0,0,1,0,0],[0,1,0,0,0,0,0,0]],![some ⟨⟨-5,3,0⟩,-122304⟩,none,none,none],![0,0,16,3]⟩ (by rfl) cone3C145
private def cone3S143 : List Block := t143 :: cone3S144
private theorem cone3C143 : Certified band3 cone3 cone3S143 :=
  certCons (a := t143) (xs := cone3S144)
    ⟨![[7,0,29,0,22,0,0,0],[1,0,0,0,0,0,0,0],[0,1,0,0,0,1,0,0],[1,0,0,0,1,0,0,0]],![some ⟨⟨1,-7,16⟩,428064⟩,none,none,none],![0,9,7,0]⟩ (by rfl) cone3C144
private def cone3S142 : List Block := t142 :: cone3S143
private theorem cone3C142 : Certified band3 cone3 cone3S142 :=
  certCons (a := t142) (xs := cone3S143)
    ⟨![[7,0,29,0,22,0,0,0],[1,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0],[0,1,0,0,0,1,0,0]],![some ⟨⟨1,-7,16⟩,428064⟩,none,none,none],![0,2,1,16]⟩ (by rfl) cone3C143

theorem cone3_cert : Certified band3 cone3 cone3 := cone3C142

#print axioms full_cert
#print axioms cone0_cert
#print axioms cone1_cert
#print axioms cone2_cert
#print axioms cone3_cert
end PolyHex.TileCert.PA
