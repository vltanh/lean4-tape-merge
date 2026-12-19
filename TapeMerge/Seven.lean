module

import all TapeMerge.Nine
public import TapeMerge.Consequences

/-!
# The comparison count at lengths seven and twelve

Smith and Lang give the worst-case cost 17. The rank-interval search
`python3 scripts/nine.py --seven` finds a tree of this depth. Its nodes
use the interval rules in `TapeMerge.Nine`.
-/

namespace TapeMerge.Seven

open TapeMerge.Nine

/- Decisions for the rank intervals. -/
private theorem node1 : Cert [(0,1)] 1 :=
  ask [(0,1)] 0 0 (move 1 (point 1)) (point 1)
private theorem node3 : Cert [(0,1), (1,1), (1,1), (1,1)] 1 :=
  combine node1 (move 1 (point 3))
private theorem node5 : Cert [(0,0), (0,1)] 1 :=
  combine (point 1) node1
private theorem node6 : Cert [(0,1), (0,1)] 2 :=
  ask [(0,1), (0,1)] 0 0 (move 1 (point 2)) node5
private theorem node7 : Cert [(0,0), (0,1), (0,1)] 2 :=
  combine (point 1) node6
private theorem node8 : Cert [(0,0), (0,0), (0,1), (0,1)] 2 :=
  combine (point 1) node7
private theorem node9 : Cert [(0,1), (0,1), (0,1), (0,1)] 3 :=
  ask [(0,1), (0,1), (0,1), (0,1)] 1 0 node3 node8
private theorem node10 : Cert [(0,1), (1,1), (1,1)] 1 :=
  combine node1 (move 1 (point 2))
private theorem node11 : Cert [(0,0), (0,0), (0,1)] 1 :=
  combine (point 1) node5
private theorem node12 : Cert [(0,1), (0,1), (0,1)] 2 :=
  ask [(0,1), (0,1), (0,1)] 1 0 node10 node11
private theorem node13 : Cert [(0,2)] 2 :=
  ask [(0,2)] 0 0 (move 1 node1) (point 1)
private theorem node14 : Cert [(0,0), (0,2)] 2 :=
  combine (point 1) node13
private theorem node15 : Cert [(0,2), (0,2)] 3 :=
  ask [(0,2), (0,2)] 0 0 (move 1 node6) node14
private theorem node16 : Cert [(0,0), (0,2), (0,2)] 3 :=
  combine (point 1) node15
private theorem node17 : Cert [(0,2), (0,2), (0,2)] 4 :=
  ask [(0,2), (0,2), (0,2)] 0 0 (move 1 node12) node16
private theorem node18 : Cert [(0,0), (0,2), (0,2), (0,2)] 4 :=
  combine (point 1) node17
private theorem node19 : Cert [(0,2), (0,2), (0,2), (0,2)] 5 :=
  ask [(0,2), (0,2), (0,2), (0,2)] 0 0 (move 1 node9) node18
private theorem node20 : Cert [(0,3)] 2 :=
  ask [(0,3)] 0 1 (move 2 node1) node1
private theorem node21 : Cert [(0,0), (0,3)] 2 :=
  combine (point 1) node20
private theorem node22 : Cert [(0,3), (0,3)] 4 :=
  ask [(0,3), (0,3)] 0 0 (move 1 node15) node21
private theorem node23 : Cert [(0,0), (0,3), (0,3)] 4 :=
  combine (point 1) node22
private theorem node24 : Cert [(0,3), (0,3), (0,3)] 5 :=
  ask [(0,3), (0,3), (0,3)] 0 0 (move 1 node17) node23
private theorem node25 : Cert [(0,0), (0,3), (0,3), (0,3)] 5 :=
  combine (point 1) node24
private theorem node26 : Cert [(0,3), (0,3), (0,3), (0,3)] 6 :=
  ask [(0,3), (0,3), (0,3), (0,3)] 0 0 (move 1 node19) node25
private theorem node27 : Cert [(0,4)] 3 :=
  ask [(0,4)] 0 1 (move 2 node13) node1
private theorem node28 : Cert [(0,0), (0,4)] 3 :=
  combine (point 1) node27
private theorem node29 : Cert [(0,4), (0,4)] 5 :=
  ask [(0,4), (0,4)] 0 0 (move 1 node22) node28
private theorem node30 : Cert [(0,0), (0,4), (0,4)] 5 :=
  combine (point 1) node29
private theorem node31 : Cert [(0,4), (0,4), (0,4)] 6 :=
  ask [(0,4), (0,4), (0,4)] 0 0 (move 1 node24) node30
private theorem node32 : Cert [(0,0), (0,4), (0,4), (0,4)] 6 :=
  combine (point 1) node31
private theorem node33 : Cert [(0,4), (0,4), (0,4), (0,4)] 7 :=
  ask [(0,4), (0,4), (0,4), (0,4)] 0 0 (move 1 node26) node32
private theorem node34 : Cert [(0,0), (1,5), (1,5), (1,5)] 6 :=
  combine (point 1) (move 1 node31)
private theorem node35 : Cert [(0,5), (1,5), (1,5), (1,5)] 8 :=
  ask [(0,5), (1,5), (1,5), (1,5)] 0 0 (move 1 node33) node34
private theorem node36 : Cert [(0,2), (4,8), (4,8), (4,8)] 8 :=
  combine node13 (move 4 node31)
private theorem node37 : Cert [(0,8), (4,8), (4,8), (4,8)] 9 :=
  ask [(0,8), (4,8), (4,8), (4,8)] 0 2 (move 3 node35) node36
private theorem node38 : Cert [(0,8), (4,8), (4,8), (4,8), (8,8)] 9 :=
  combine node37 (move 8 (point 1))
private theorem node39 : Cert [(0,1), (2,4)] 3 :=
  combine node1 (move 2 node13)
private theorem node40 : Cert [(0,4), (2,4)] 4 :=
  ask [(0,4), (2,4)] 0 1 (move 2 node15) node39
private theorem node41 : Cert [(0,4), (2,4), (4,4)] 4 :=
  combine node40 (move 4 (point 1))
private theorem node42 : Cert [(0,3), (3,3)] 2 :=
  combine node20 (move 3 (point 1))
private theorem node43 : Cert [(0,3), (3,3), (3,3)] 2 :=
  combine node42 (move 3 (point 1))
private theorem node44 : Cert [(0,2), (2,2), (2,3)] 3 :=
  combine node13 (move 2 node5)
private theorem node45 : Cert [(0,3), (2,3), (2,3)] 4 :=
  ask [(0,3), (2,3), (2,3)] 1 2 node43 node44
private theorem node46 : Cert [(0,4), (2,4), (2,4)] 5 :=
  ask [(0,4), (2,4), (2,4)] 2 3 node41 node45
private theorem node47 : Cert [(0,4), (2,4), (2,4), (4,4)] 5 :=
  combine node46 (move 4 (point 1))
private theorem node48 : Cert [(0,4), (2,4), (2,4), (4,4), (4,4)] 5 :=
  combine node47 (move 4 (point 1))
private theorem node49 : Cert [(0,2), (2,2)] 2 :=
  combine node13 (move 2 (point 1))
private theorem node50 : Cert [(0,3), (2,3)] 3 :=
  ask [(0,3), (2,3)] 1 2 node42 node49
private theorem node51 : Cert [(0,3), (2,3), (3,3)] 3 :=
  combine node50 (move 3 (point 1))
private theorem node52 : Cert [(0,3), (2,3), (3,3), (3,3)] 3 :=
  combine node51 (move 3 (point 1))
private theorem node53 : Cert [(0,3), (2,3), (3,3), (3,3), (3,4)] 4 :=
  combine node52 (move 3 node1)
private theorem node54 : Cert [(0,2), (2,2), (2,2)] 2 :=
  combine node49 (move 2 (point 1))
private theorem node55 : Cert [(0,1), (0,2)] 3 :=
  ask [(0,1), (0,2)] 0 0 (move 1 node5) node14
private theorem node56 : Cert [(0,2), (2,2), (2,2), (2,3), (2,4)] 5 :=
  combine node54 (move 2 node55)
private theorem node57 : Cert [(0,3), (2,3), (2,3), (2,3), (2,4)] 6 :=
  ask [(0,3), (2,3), (2,3), (2,3), (2,4)] 2 2 node53 node56
private theorem node58 : Cert [(0,4), (2,4), (2,4), (2,4), (2,4)] 7 :=
  ask [(0,4), (2,4), (2,4), (2,4), (2,4)] 3 3 node48 node57
private theorem node59 : Cert [(0,2), (5,7), (5,7), (5,7), (5,7)] 7 :=
  combine node13 (move 5 node19)
private theorem node60 : Cert [(0,7), (5,7), (5,7), (5,7), (5,7)] 8 :=
  ask [(0,7), (5,7), (5,7), (5,7), (5,7)] 0 2 (move 3 node58) node59
private theorem node61 : Cert [(0,4), (4,4)] 3 :=
  combine node27 (move 4 (point 1))
private theorem node62 : Cert [(0,4), (4,4), (4,7), (4,7), (4,7)] 8 :=
  combine node61 (move 4 node24)
private theorem node63 : Cert [(0,7), (4,7), (4,7), (4,7), (4,7)] 9 :=
  ask [(0,7), (4,7), (4,7), (4,7), (4,7)] 1 4 node60 node62
private theorem node64 : Cert [(0,8), (4,8), (4,8), (4,8), (4,8)] 10 :=
  ask [(0,8), (4,8), (4,8), (4,8), (4,8)] 4 7 node38 node63
private theorem node65 : Cert [(0,0), (1,5), (1,5)] 5 :=
  combine (point 1) (move 1 node29)
private theorem node66 : Cert [(0,5), (1,5), (1,5)] 7 :=
  ask [(0,5), (1,5), (1,5)] 0 0 (move 1 node31) node65
private theorem node67 : Cert [(0,0), (0,5), (1,5), (1,5)] 7 :=
  combine (point 1) node66
private theorem node68 : Cert [(0,3), (3,3), (3,8), (4,8), (4,8)] 9 :=
  combine node20 (move 3 node67)
private theorem node69 : Cert [(0,0), (1,3)] 2 :=
  combine (point 1) (move 1 node13)
private theorem node70 : Cert [(0,3), (1,3)] 4 :=
  ask [(0,3), (1,3)] 0 0 (move 1 node15) node69
private theorem node71 : Cert [(0,2), (4,6)] 4 :=
  combine node13 (move 4 node13)
private theorem node72 : Cert [(0,6), (4,6)] 5 :=
  ask [(0,6), (4,6)] 0 2 (move 3 node70) node71
private theorem node73 : Cert [(0,6), (4,6), (6,6)] 5 :=
  combine node72 (move 6 (point 1))
private theorem node74 : Cert [(0,1), (1,1), (1,2)] 2 :=
  combine node1 (move 1 node5)
private theorem node75 : Cert [(0,2), (1,2), (1,2)] 3 :=
  ask [(0,2), (1,2), (1,2)] 1 1 node54 node74
private theorem node76 : Cert [(0,2), (4,5), (4,5)] 4 :=
  combine node13 (move 4 node6)
private theorem node77 : Cert [(0,5), (4,5), (4,5)] 5 :=
  ask [(0,5), (4,5), (4,5)] 0 2 (move 3 node75) node76
private theorem node78 : Cert [(0,6), (4,6), (4,6)] 6 :=
  ask [(0,6), (4,6), (4,6)] 2 5 node73 node77
private theorem node79 : Cert [(0,3), (3,3), (3,6)] 4 :=
  combine node20 (move 3 node21)
private theorem node80 : Cert [(0,2), (2,2), (2,6)] 5 :=
  combine node13 (move 2 node28)
private theorem node81 : Cert [(0,3), (2,3), (2,6)] 6 :=
  ask [(0,3), (2,3), (2,6)] 1 2 node79 node80
private theorem node82 : Cert [(0,6), (2,6), (2,6)] 7 :=
  ask [(0,6), (2,6), (2,6)] 1 3 node78 node81
private theorem node83 : Cert [(0,0), (0,6), (2,6), (2,6)] 7 :=
  combine (point 1) node82
private theorem node84 : Cert [(0,2), (2,2), (2,8), (4,8), (4,8)] 9 :=
  combine node13 (move 2 node83)
private theorem node85 : Cert [(0,3), (2,3), (2,8), (4,8), (4,8)] 10 :=
  ask [(0,3), (2,3), (2,8), (4,8), (4,8)] 1 2 node68 node84
private theorem node86 : Cert [(0,8), (2,8), (2,8), (4,8), (4,8)] 11 :=
  ask [(0,8), (2,8), (2,8), (4,8), (4,8)] 1 3 node64 node85
private theorem node87 : Cert [(0,5), (0,5), (1,5), (1,5)] 8 :=
  ask [(0,5), (0,5), (1,5), (1,5)] 0 0 (move 1 node33) node67
private theorem node88 : Cert [(0,6), (0,6), (2,6), (2,6)] 9 :=
  ask [(0,6), (0,6), (2,6), (2,6)] 0 0 (move 1 node87) node83
private theorem node89 : Cert [(0,3), (6,12), (6,12), (8,12), (8,12)] 11 :=
  combine node20 (move 6 node88)
private theorem node90 : Cert [(0,12), (6,12), (6,12), (8,12), (8,12)] 12 :=
  ask [(0,12), (6,12), (6,12), (8,12), (8,12)] 0 3 (move 4 node86) node89
private theorem node91 : Cert [(0,5)] 3 :=
  ask [(0,5)] 0 2 (move 3 node13) node13
private theorem node92 : Cert [(0,0), (0,5)] 3 :=
  combine (point 1) node91
private theorem node93 : Cert [(0,1), (0,5)] 4 :=
  ask [(0,1), (0,5)] 0 0 (move 1 node28) node92
private theorem node94 : Cert [(0,5), (0,5)] 5 :=
  ask [(0,5), (0,5)] 0 1 (move 2 node22) node93
private theorem node95 : Cert [(0,3), (5,7)] 4 :=
  combine node20 (move 5 node13)
private theorem node96 : Cert [(0,7), (5,7)] 5 :=
  ask [(0,7), (5,7)] 0 3 (move 4 node70) node95
private theorem node97 : Cert [(0,7), (5,7), (7,7)] 5 :=
  combine node96 (move 7 (point 1))
private theorem node98 : Cert [(0,2), (5,6), (5,6)] 4 :=
  combine node13 (move 5 node6)
private theorem node99 : Cert [(0,6), (5,6), (5,6)] 5 :=
  ask [(0,6), (5,6), (5,6)] 0 2 (move 3 node45) node98
private theorem node100 : Cert [(0,7), (5,7), (5,7)] 6 :=
  ask [(0,7), (5,7), (5,7)] 2 6 node97 node99
private theorem node101 : Cert [(0,4), (4,4), (4,7)] 5 :=
  combine node27 (move 4 node21)
private theorem node102 : Cert [(0,3), (3,3), (3,7)] 5 :=
  combine node20 (move 3 node28)
private theorem node103 : Cert [(0,4), (3,4), (3,7)] 6 :=
  ask [(0,4), (3,4), (3,7)] 1 3 node101 node102
private theorem node104 : Cert [(0,7), (3,7), (3,7)] 7 :=
  ask [(0,7), (3,7), (3,7)] 1 4 node100 node103
private theorem node105 : Cert [(0,5), (0,5), (5,12), (8,12), (8,12)] 12 :=
  combine node94 (move 5 node104)
private theorem node106 : Cert [(0,12), (0,12), (5,12), (8,12), (8,12)] 13 :=
  ask [(0,12), (0,12), (5,12), (8,12), (8,12)] 1 5 node90 node105
private theorem node107 : Cert [(0,12), (0,12), (5,12), (8,12), (8,12), (12,12)] 13 :=
  combine node106 (move 12 (point 1))
private theorem node108 : Cert [(0,0), (1,4), (1,4)] 4 :=
  combine (point 1) (move 1 node22)
private theorem node109 : Cert [(0,4), (1,4), (1,4)] 6 :=
  ask [(0,4), (1,4), (1,4)] 0 0 (move 1 node24) node108
private theorem node110 : Cert [(0,2), (4,7), (4,7)] 6 :=
  combine node13 (move 4 node22)
private theorem node111 : Cert [(0,7), (4,7), (4,7)] 7 :=
  ask [(0,7), (4,7), (4,7)] 0 2 (move 3 node109) node110
private theorem node112 : Cert [(0,7), (4,7), (4,7), (7,7)] 7 :=
  combine node111 (move 7 (point 1))
private theorem node113 : Cert [(0,6)] 3 :=
  ask [(0,6)] 0 2 (move 3 node20) node13
private theorem node114 : Cert [(0,6), (6,6)] 3 :=
  combine node113 (move 6 (point 1))
private theorem node115 : Cert [(0,5), (5,5)] 3 :=
  combine node91 (move 5 (point 1))
private theorem node116 : Cert [(0,6), (5,6)] 4 :=
  ask [(0,6), (5,6)] 1 5 node114 node115
private theorem node117 : Cert [(0,6), (5,6), (6,6)] 4 :=
  combine node116 (move 6 (point 1))
private theorem node118 : Cert [(0,6), (5,6), (6,6), (6,6)] 4 :=
  combine node117 (move 6 (point 1))
private theorem node119 : Cert [(0,5), (5,5), (5,5)] 3 :=
  combine node115 (move 5 (point 1))
private theorem node120 : Cert [(0,5), (5,5), (5,5), (5,6)] 4 :=
  combine node119 (move 5 node1)
private theorem node121 : Cert [(0,6), (5,6), (5,6), (5,6)] 5 :=
  ask [(0,6), (5,6), (5,6), (5,6)] 2 5 node118 node120
private theorem node122 : Cert [(0,4), (4,4), (4,6), (4,6)] 6 :=
  combine node61 (move 4 node15)
private theorem node123 : Cert [(0,6), (4,6), (4,6), (4,6)] 7 :=
  ask [(0,6), (4,6), (4,6), (4,6)] 1 4 node121 node122
private theorem node124 : Cert [(0,7), (4,7), (4,7), (4,7)] 8 :=
  ask [(0,7), (4,7), (4,7), (4,7)] 3 6 node112 node123
private theorem node125 : Cert [(0,1), (1,4)] 3 :=
  combine node1 (move 1 node20)
private theorem node126 : Cert [(0,4), (1,4)] 4 :=
  ask [(0,4), (1,4)] 0 1 (move 2 node15) node125
private theorem node127 : Cert [(0,3), (3,3), (3,7), (4,7)] 6 :=
  combine node42 (move 3 node126)
private theorem node128 : Cert [(0,1), (2,5)] 3 :=
  combine node1 (move 2 node20)
private theorem node129 : Cert [(0,5), (2,5)] 5 :=
  ask [(0,5), (2,5)] 0 1 (move 2 node22) node128
private theorem node130 : Cert [(0,2), (2,2), (2,7), (4,7)] 7 :=
  combine node49 (move 2 node129)
private theorem node131 : Cert [(0,3), (2,3), (2,7), (4,7)] 8 :=
  ask [(0,3), (2,3), (2,7), (4,7)] 1 2 node127 node130
private theorem node132 : Cert [(0,7), (2,7), (2,7), (4,7)] 9 :=
  ask [(0,7), (2,7), (2,7), (4,7)] 1 3 node124 node131
private theorem node133 : Cert [(0,0), (0,4), (1,4)] 4 :=
  combine (point 1) node126
private theorem node134 : Cert [(0,4), (0,4), (1,4)] 6 :=
  ask [(0,4), (0,4), (1,4)] 0 0 (move 1 node24) node133
private theorem node135 : Cert [(0,0), (0,5), (2,5)] 5 :=
  combine (point 1) node129
private theorem node136 : Cert [(0,5), (0,5), (2,5)] 7 :=
  ask [(0,5), (0,5), (2,5)] 0 0 (move 1 node134) node135
private theorem node137 : Cert [(0,3), (6,11), (6,11), (8,11)] 9 :=
  combine node20 (move 6 node136)
private theorem node138 : Cert [(0,11), (6,11), (6,11), (8,11)] 10 :=
  ask [(0,11), (6,11), (6,11), (8,11)] 0 3 (move 4 node132) node137
private theorem node139 : Cert [(0,2), (3,6)] 4 :=
  combine node13 (move 3 node20)
private theorem node140 : Cert [(0,6), (3,6)] 5 :=
  ask [(0,6), (3,6)] 0 2 (move 3 node22) node139
private theorem node141 : Cert [(0,5), (0,5), (5,11), (8,11)] 10 :=
  combine node94 (move 5 node140)
private theorem node142 : Cert [(0,11), (0,11), (5,11), (8,11)] 11 :=
  ask [(0,11), (0,11), (5,11), (8,11)] 1 5 node138 node141
private theorem node143 : Cert [(0,11), (0,11), (5,11), (8,11), (11,11)] 11 :=
  combine node142 (move 11 (point 1))
private theorem node144 : Cert [(0,0), (1,2)] 1 :=
  combine (point 1) (move 1 node1)
private theorem node145 : Cert [(0,2), (1,2)] 3 :=
  ask [(0,2), (1,2)] 0 0 (move 1 node6) node144
private theorem node146 : Cert [(0,0), (0,2), (1,2)] 3 :=
  combine (point 1) node145
private theorem node147 : Cert [(0,2), (0,2), (1,2)] 4 :=
  ask [(0,2), (0,2), (1,2)] 0 0 (move 1 node12) node146
private theorem node148 : Cert [(0,2), (0,2), (1,2), (2,2)] 4 :=
  combine node147 (move 2 (point 1))
private theorem node149 : Cert [(0,2), (0,2), (1,2), (2,2), (2,2)] 4 :=
  combine node148 (move 2 (point 1))
private theorem node150 : Cert [(0,1), (0,1), (1,1), (1,1), (1,2)] 3 :=
  combine node6 (move 1 node11)
private theorem node151 : Cert [(0,2), (0,2), (1,2), (1,2), (1,2)] 5 :=
  ask [(0,2), (0,2), (1,2), (1,2), (1,2)] 3 1 node149 node150
private theorem node152 : Cert [(0,2), (1,2), (2,2)] 3 :=
  combine node145 (move 2 (point 1))
private theorem node153 : Cert [(0,2), (1,2), (2,2), (2,2)] 3 :=
  combine node152 (move 2 (point 1))
private theorem node154 : Cert [(0,1), (1,1), (1,1), (1,2)] 2 :=
  combine node1 (move 1 node11)
private theorem node155 : Cert [(0,2), (1,2), (1,2), (1,2)] 4 :=
  ask [(0,2), (1,2), (1,2), (1,2)] 2 1 node153 node154
private theorem node156 : Cert [(0,1), (2,4), (3,4), (3,4), (3,4)] 5 :=
  combine node1 (move 2 node155)
private theorem node157 : Cert [(0,4), (2,4), (3,4), (3,4), (3,4)] 6 :=
  ask [(0,4), (2,4), (3,4), (3,4), (3,4)] 0 1 (move 2 node151) node156
private theorem node158 : Cert [(0,2), (5,7), (6,7), (6,7), (6,7)] 6 :=
  combine node13 (move 5 node155)
private theorem node159 : Cert [(0,7), (5,7), (6,7), (6,7), (6,7)] 7 :=
  ask [(0,7), (5,7), (6,7), (6,7), (6,7)] 0 2 (move 3 node157) node158
private theorem node160 : Cert [(0,4), (0,4), (6,7), (6,7), (6,7)] 7 :=
  combine node29 (move 6 node12)
private theorem node161 : Cert [(0,7), (0,7), (6,7), (6,7), (6,7)] 8 :=
  ask [(0,7), (0,7), (6,7), (6,7), (6,7)] 1 4 node159 node160
private theorem node162 : Cert [(0,5), (0,5), (5,5)] 5 :=
  combine node94 (move 5 (point 1))
private theorem node163 : Cert [(0,5), (0,5), (5,5), (5,7), (5,7)] 8 :=
  combine node162 (move 5 node15)
private theorem node164 : Cert [(0,7), (0,7), (5,7), (5,7), (5,7)] 9 :=
  ask [(0,7), (0,7), (5,7), (5,7), (5,7)] 2 5 node161 node163
private theorem node165 : Cert [(0,5), (4,5)] 4 :=
  ask [(0,5), (4,5)] 1 4 node115 node61
private theorem node166 : Cert [(0,5), (4,5), (5,5)] 4 :=
  combine node165 (move 5 (point 1))
private theorem node167 : Cert [(0,5), (4,5), (5,5), (5,5)] 4 :=
  combine node166 (move 5 (point 1))
private theorem node168 : Cert [(0,4), (4,4), (4,4)] 3 :=
  combine node61 (move 4 (point 1))
private theorem node169 : Cert [(0,4), (4,4), (4,4), (4,5)] 4 :=
  combine node168 (move 4 node1)
private theorem node170 : Cert [(0,5), (4,5), (4,5), (4,5)] 5 :=
  ask [(0,5), (4,5), (4,5), (4,5)] 2 4 node167 node169
private theorem node171 : Cert [(0,3), (3,3), (3,5), (3,5)] 5 :=
  combine node42 (move 3 node15)
private theorem node172 : Cert [(0,5), (3,5), (3,5), (3,5)] 6 :=
  ask [(0,5), (3,5), (3,5), (3,5)] 1 3 node170 node171
private theorem node173 : Cert [(0,2), (5,10), (8,10), (8,10), (8,10)] 8 :=
  combine node13 (move 5 node172)
private theorem node174 : Cert [(0,2), (3,4)] 3 :=
  combine node13 (move 3 node1)
private theorem node175 : Cert [(0,2), (0,4)] 4 :=
  ask [(0,2), (0,4)] 1 2 node174 node15
private theorem node176 : Cert [(0,2), (0,4), (8,10), (8,10), (8,10)] 8 :=
  combine node175 (move 8 node17)
private theorem node177 : Cert [(0,2), (0,10), (8,10), (8,10), (8,10)] 9 :=
  ask [(0,2), (0,10), (8,10), (8,10), (8,10)] 1 4 node173 node176
private theorem node178 : Cert [(0,10), (0,10), (8,10), (8,10), (8,10)] 10 :=
  ask [(0,10), (0,10), (8,10), (8,10), (8,10)] 0 2 (move 3 node164) node177
private theorem node179 : Cert [(0,1), (3,4), (3,4)] 3 :=
  combine node1 (move 3 node6)
private theorem node180 : Cert [(0,4), (3,4), (3,4)] 4 :=
  ask [(0,4), (3,4), (3,4)] 0 1 (move 2 node75) node179
private theorem node181 : Cert [(0,2), (0,2), (3,4)] 4 :=
  combine node15 (move 3 node1)
private theorem node182 : Cert [(0,4), (0,4), (3,4)] 5 :=
  ask [(0,4), (0,4), (3,4)] 1 2 node180 node181
private theorem node183 : Cert [(0,5), (0,5), (3,5)] 6 :=
  ask [(0,5), (0,5), (3,5)] 2 4 node162 node182
private theorem node184 : Cert [(0,0), (0,6), (4,6)] 5 :=
  combine (point 1) node72
private theorem node185 : Cert [(0,0), (0,7), (5,7)] 5 :=
  combine (point 1) node96
private theorem node186 : Cert [(0,1), (0,7), (5,7)] 6 :=
  ask [(0,1), (0,7), (5,7)] 0 0 (move 1 node184) node185
private theorem node187 : Cert [(0,7), (0,7), (5,7)] 7 :=
  ask [(0,7), (0,7), (5,7)] 0 1 (move 2 node183) node186
private theorem node188 : Cert [(0,7), (0,7), (5,7), (8,10), (8,10)] 10 :=
  combine node187 (move 8 node15)
private theorem node189 : Cert [(0,10), (0,10), (5,10), (8,10), (8,10)] 11 :=
  ask [(0,10), (0,10), (5,10), (8,10), (8,10)] 2 7 node178 node188
private theorem node190 : Cert [(0,11), (0,11), (5,11), (8,11), (8,11)] 12 :=
  ask [(0,11), (0,11), (5,11), (8,11), (8,11)] 4 10 node143 node189
private theorem node191 : Cert [(0,11), (0,11), (5,11), (8,11), (8,11), (11,11)] 12 :=
  combine node190 (move 11 (point 1))
private theorem node192 : Cert [(0,4), (4,4), (4,6), (5,6)] 6 :=
  combine node61 (move 4 node145)
private theorem node193 : Cert [(0,6), (4,6), (4,6), (5,6)] 7 :=
  ask [(0,6), (4,6), (4,6), (5,6)] 1 4 node121 node192
private theorem node194 : Cert [(0,3), (3,3), (3,6), (5,6)] 5 :=
  combine node42 (move 3 node50)
private theorem node195 : Cert [(0,4), (3,4)] 4 :=
  ask [(0,4), (3,4)] 1 3 node61 node42
private theorem node196 : Cert [(0,2), (2,2), (2,6), (5,6)] 6 :=
  combine node49 (move 2 node195)
private theorem node197 : Cert [(0,3), (2,3), (2,6), (5,6)] 7 :=
  ask [(0,3), (2,3), (2,6), (5,6)] 1 2 node194 node196
private theorem node198 : Cert [(0,6), (2,6), (2,6), (5,6)] 8 :=
  ask [(0,6), (2,6), (2,6), (5,6)] 1 3 node193 node197
private theorem node199 : Cert [(0,3), (6,10), (6,10), (9,10)] 7 :=
  combine node20 (move 6 node182)
private theorem node200 : Cert [(0,10), (6,10), (6,10), (9,10)] 9 :=
  ask [(0,10), (6,10), (6,10), (9,10)] 0 3 (move 4 node198) node199
private theorem node201 : Cert [(0,5), (0,5), (5,10), (9,10)] 9 :=
  combine node94 (move 5 node165)
private theorem node202 : Cert [(0,10), (0,10), (5,10), (9,10)] 10 :=
  ask [(0,10), (0,10), (5,10), (9,10)] 1 5 node200 node201
private theorem node203 : Cert [(0,10), (0,10), (5,10), (9,10), (10,10)] 10 :=
  combine node202 (move 10 (point 1))
private theorem node204 : Cert [(0,10), (0,10), (5,10), (9,10), (10,10), (10,10)] 10 :=
  combine node203 (move 10 (point 1))
private theorem node205 : Cert [(0,0), (0,5), (4,5)] 4 :=
  combine (point 1) node165
private theorem node206 : Cert [(0,0), (0,6), (5,6)] 4 :=
  combine (point 1) node116
private theorem node207 : Cert [(0,1), (0,6), (5,6)] 5 :=
  ask [(0,1), (0,6), (5,6)] 0 0 (move 1 node205) node206
private theorem node208 : Cert [(0,6), (0,6), (5,6)] 6 :=
  ask [(0,6), (0,6), (5,6)] 0 1 (move 2 node182) node207
private theorem node209 : Cert [(0,2), (5,9)] 5 :=
  combine node13 (move 5 node27)
private theorem node210 : Cert [(0,2), (0,9)] 6 :=
  ask [(0,2), (0,9)] 1 4 node209 node175
private theorem node211 : Cert [(0,2), (0,9), (9,9)] 6 :=
  combine node210 (move 9 (point 1))
private theorem node212 : Cert [(0,2), (5,8)] 4 :=
  combine node13 (move 5 node20)
private theorem node213 : Cert [(0,2), (0,8)] 5 :=
  ask [(0,2), (0,8)] 1 4 node212 node175
private theorem node214 : Cert [(0,2), (0,8), (8,8)] 5 :=
  combine node213 (move 8 (point 1))
private theorem node215 : Cert [(0,2), (0,9), (8,9)] 7 :=
  ask [(0,2), (0,9), (8,9)] 2 8 node211 node214
private theorem node216 : Cert [(0,9), (0,9), (8,9)] 8 :=
  ask [(0,9), (0,9), (8,9)] 0 2 (move 3 node208) node215
private theorem node217 : Cert [(0,9), (0,9), (5,9)] 9 :=
  ask [(0,9), (0,9), (5,9)] 2 7 node216 node187
private theorem node218 : Cert [(0,9), (0,9), (5,9), (9,9)] 9 :=
  combine node217 (move 9 (point 1))
private theorem node219 : Cert [(0,9), (0,9), (5,9), (9,9), (9,9)] 9 :=
  combine node218 (move 9 (point 1))
private theorem node220 : Cert [(0,9), (0,9), (5,9), (9,9), (9,9), (9,10)] 10 :=
  combine node219 (move 9 node1)
private theorem node221 : Cert [(0,10), (0,10), (5,10), (9,10), (9,10), (9,10)] 11 :=
  ask [(0,10), (0,10), (5,10), (9,10), (9,10), (9,10)] 4 9 node204 node220
private theorem node222 : Cert [(0,3), (5,8)] 4 :=
  combine node20 (move 5 node20)
private theorem node223 : Cert [(0,8), (5,8)] 5 :=
  ask [(0,8), (5,8)] 0 3 (move 4 node126) node222
private theorem node224 : Cert [(0,8), (5,8), (8,8)] 5 :=
  combine node223 (move 8 (point 1))
private theorem node225 : Cert [(0,8), (5,8), (5,8)] 7 :=
  ask [(0,8), (5,8), (5,8)] 2 7 node224 node100
private theorem node226 : Cert [(0,4), (0,4), (5,8)] 7 :=
  combine node29 (move 5 node20)
private theorem node227 : Cert [(0,8), (0,8), (5,8)] 8 :=
  ask [(0,8), (0,8), (5,8)] 1 4 node225 node226
private theorem node228 : Cert [(0,8), (0,8), (5,8), (8,8)] 8 :=
  combine node227 (move 8 (point 1))
private theorem node229 : Cert [(0,8), (0,8), (5,8), (8,8), (8,10), (8,10)] 11 :=
  combine node228 (move 8 node15)
private theorem node230 : Cert [(0,10), (0,10), (5,10), (8,10), (8,10), (8,10)] 12 :=
  ask [(0,10), (0,10), (5,10), (8,10), (8,10), (8,10)] 3 8 node221 node229
private theorem node231 : Cert [(0,11), (0,11), (5,11), (8,11), (8,11), (8,11)] 13 :=
  ask [(0,11), (0,11), (5,11), (8,11), (8,11), (8,11)] 5 10 node191 node230
private theorem node232 : Cert [(0,12), (0,12), (5,12), (8,12), (8,12), (8,12)] 14 :=
  ask [(0,12), (0,12), (5,12), (8,12), (8,12), (8,12)] 5 11 node107 node231
private theorem node233 : Cert [(0,12), (0,12), (5,12), (8,12), (8,12), (8,12), (12,12)] 14 :=
  combine node232 (move 12 (point 1))
private theorem node234 : Cert [(0,2), (1,2), (2,2), (2,2), (2,2)] 3 :=
  combine node153 (move 2 (point 1))
private theorem node235 : Cert [(0,1), (1,1), (1,1), (1,2), (1,2)] 3 :=
  combine node1 (move 1 node8)
private theorem node236 : Cert [(0,2), (1,2), (1,2), (1,2), (1,2)] 4 :=
  ask [(0,2), (1,2), (1,2), (1,2), (1,2)] 2 1 node234 node235
private theorem node237 : Cert [(0,1), (3,4), (3,4), (3,4), (3,4)] 4 :=
  combine node1 (move 3 node9)
private theorem node238 : Cert [(0,4), (3,4), (3,4), (3,4), (3,4)] 5 :=
  ask [(0,4), (3,4), (3,4), (3,4), (3,4)] 0 1 (move 2 node236) node237
private theorem node239 : Cert [(0,2), (0,2), (3,4), (3,4), (3,4)] 5 :=
  combine node15 (move 3 node12)
private theorem node240 : Cert [(0,4), (0,4), (3,4), (3,4), (3,4)] 6 :=
  ask [(0,4), (0,4), (3,4), (3,4), (3,4)] 1 2 node238 node239
private theorem node241 : Cert [(0,1), (0,6), (5,6), (6,6)] 5 :=
  combine node207 (move 6 (point 1))
private theorem node242 : Cert [(0,1), (0,6), (5,6), (6,6), (6,6)] 5 :=
  combine node241 (move 6 (point 1))
private theorem node243 : Cert [(0,1), (0,5), (5,5)] 4 :=
  combine node93 (move 5 (point 1))
private theorem node244 : Cert [(0,1), (0,5), (5,5), (5,5)] 4 :=
  combine node243 (move 5 (point 1))
private theorem node245 : Cert [(0,1), (0,5), (5,5), (5,5), (5,6)] 5 :=
  combine node244 (move 5 node1)
private theorem node246 : Cert [(0,1), (0,6), (5,6), (5,6), (5,6)] 6 :=
  ask [(0,1), (0,6), (5,6), (5,6), (5,6)] 3 5 node242 node245
private theorem node247 : Cert [(0,6), (0,6), (5,6), (5,6), (5,6)] 7 :=
  ask [(0,6), (0,6), (5,6), (5,6), (5,6)] 0 1 (move 2 node240) node246
private theorem node248 : Cert [(0,4), (0,4), (4,4)] 5 :=
  combine node29 (move 4 (point 1))
private theorem node249 : Cert [(0,4), (0,4), (4,4), (4,6), (4,6)] 8 :=
  combine node248 (move 4 node15)
private theorem node250 : Cert [(0,6), (0,6), (4,6), (4,6), (4,6)] 9 :=
  ask [(0,6), (0,6), (4,6), (4,6), (4,6)] 2 4 node247 node249
private theorem node251 : Cert [(0,6), (0,6), (4,6), (4,6), (4,6), (6,6)] 9 :=
  combine node250 (move 6 (point 1))
private theorem node252 : Cert [(0,6), (0,6), (4,6), (4,6), (4,6), (6,6), (6,6)] 9 :=
  combine node251 (move 6 (point 1))
private theorem node253 : Cert [(0,3), (0,3), (4,5)] 5 :=
  combine node22 (move 4 node1)
private theorem node254 : Cert [(0,5), (0,5), (4,5)] 6 :=
  ask [(0,5), (0,5), (4,5)] 1 3 node77 node253
private theorem node255 : Cert [(0,5), (0,5), (4,5), (5,5)] 6 :=
  combine node254 (move 5 (point 1))
private theorem node256 : Cert [(0,5), (0,5), (4,5), (5,5), (5,5)] 6 :=
  combine node255 (move 5 (point 1))
private theorem node257 : Cert [(0,5), (0,5), (4,5), (5,5), (5,5), (5,5)] 6 :=
  combine node256 (move 5 (point 1))
private theorem node258 : Cert [(0,4), (0,4), (4,4), (4,4)] 5 :=
  combine node248 (move 4 (point 1))
private theorem node259 : Cert [(0,4), (0,4), (4,4), (4,4), (4,5), (4,5)] 7 :=
  combine node258 (move 4 node6)
private theorem node260 : Cert [(0,5), (0,5), (4,5), (4,5), (4,5), (4,5)] 8 :=
  ask [(0,5), (0,5), (4,5), (4,5), (4,5), (4,5)] 3 4 node257 node259
private theorem node261 : Cert [(0,5), (0,5), (4,5), (4,5), (4,5), (4,5), (6,6)] 8 :=
  combine node260 (move 6 (point 1))
private theorem node262 : Cert [(0,3), (0,3), (3,3)] 4 :=
  combine node22 (move 3 (point 1))
private theorem node263 : Cert [(0,3), (0,3), (3,3), (3,3)] 4 :=
  combine node262 (move 3 (point 1))
private theorem node264 : Cert [(0,2), (0,2), (2,2), (2,3)] 4 :=
  combine node15 (move 2 node5)
private theorem node265 : Cert [(0,3), (0,3), (2,3), (2,3)] 5 :=
  ask [(0,3), (0,3), (2,3), (2,3)] 2 2 node263 node264
private theorem node266 : Cert [(0,1), (3,5), (4,5), (4,5)] 4 :=
  combine node1 (move 3 node75)
private theorem node267 : Cert [(0,1), (0,2), (4,5), (4,5)] 5 :=
  combine node55 (move 4 node6)
private theorem node268 : Cert [(0,1), (0,5), (4,5), (4,5)] 6 :=
  ask [(0,1), (0,5), (4,5), (4,5)] 1 2 node266 node267
private theorem node269 : Cert [(0,5), (0,5), (4,5), (4,5)] 7 :=
  ask [(0,5), (0,5), (4,5), (4,5)] 0 1 (move 2 node265) node268
private theorem node270 : Cert [(0,5), (0,5), (4,5), (4,5), (5,5)] 7 :=
  combine node269 (move 5 (point 1))
private theorem node271 : Cert [(0,5), (0,5), (4,5), (4,5), (5,5), (5,5)] 7 :=
  combine node270 (move 5 (point 1))
private theorem node272 : Cert [(0,5), (0,5), (4,5), (4,5), (5,5), (5,5), (5,5)] 7 :=
  combine node271 (move 5 (point 1))
private theorem node273 : Cert [(0,4), (0,4), (4,4), (4,4), (4,4)] 5 :=
  combine node258 (move 4 (point 1))
private theorem node274 : Cert [(0,4), (0,4), (4,4), (4,4), (4,4), (4,5), (4,5)] 7 :=
  combine node273 (move 4 node6)
private theorem node275 : Cert [(0,5), (0,5), (4,5), (4,5), (4,5), (4,5), (4,5)] 8 :=
  ask [(0,5), (0,5), (4,5), (4,5), (4,5), (4,5), (4,5)] 4 4 node272 node274
private theorem node276 : Cert [(0,5), (0,5), (4,5), (4,5), (4,5), (4,5), (4,6)] 9 :=
  ask [(0,5), (0,5), (4,5), (4,5), (4,5), (4,5), (4,6)] 6 5 node261 node275
private theorem node277 : Cert [(0,6), (0,6), (4,6), (4,6), (4,6), (4,6), (4,6)] 10 :=
  ask [(0,6), (0,6), (4,6), (4,6), (4,6), (4,6), (4,6)] 5 5 node252 node276
private theorem node278 : Cert [(0,3), (0,3), (3,3), (3,6), (3,6), (3,6), (3,6)] 10 :=
  combine node262 (move 3 node26)
private theorem node279 : Cert [(0,6), (0,6), (3,6), (3,6), (3,6), (3,6), (3,6)] 11 :=
  ask [(0,6), (0,6), (3,6), (3,6), (3,6), (3,6), (3,6)] 2 3 node277 node278
private theorem node280 : Cert [(0,0), (0,2), (0,2), (1,2)] 4 :=
  combine (point 1) node147
private theorem node281 : Cert [(0,2), (0,2), (0,2), (1,2)] 5 :=
  ask [(0,2), (0,2), (0,2), (1,2)] 0 0 (move 1 node9) node280
private theorem node282 : Cert [(0,0), (0,3), (2,3)] 3 :=
  combine (point 1) node50
private theorem node283 : Cert [(0,3), (0,3), (2,3)] 5 :=
  ask [(0,3), (0,3), (2,3)] 0 0 (move 1 node147) node282
private theorem node284 : Cert [(0,0), (0,3), (0,3), (2,3)] 5 :=
  combine (point 1) node283
private theorem node285 : Cert [(0,3), (0,3), (0,3), (2,3)] 6 :=
  ask [(0,3), (0,3), (0,3), (2,3)] 0 0 (move 1 node281) node284
private theorem node286 : Cert [(0,0), (1,4), (1,4), (3,4)] 5 :=
  combine (point 1) (move 1 node283)
private theorem node287 : Cert [(0,4), (1,4), (1,4), (3,4)] 7 :=
  ask [(0,4), (1,4), (1,4), (3,4)] 0 0 (move 1 node285) node286
private theorem node288 : Cert [(0,4), (1,4), (1,4), (3,4), (4,4)] 7 :=
  combine node287 (move 4 (point 1))
private theorem node289 : Cert [(0,4), (1,4), (1,4), (3,4), (4,4), (4,4)] 7 :=
  combine node288 (move 4 (point 1))
private theorem node290 : Cert [(0,0), (1,3), (1,3)] 3 :=
  combine (point 1) (move 1 node15)
private theorem node291 : Cert [(0,3), (1,3), (1,3)] 5 :=
  ask [(0,3), (1,3), (1,3)] 0 0 (move 1 node17) node290
private theorem node292 : Cert [(0,3), (1,3), (1,3), (3,3)] 5 :=
  combine node291 (move 3 (point 1))
private theorem node293 : Cert [(0,3), (1,3), (1,3), (3,3), (3,3)] 5 :=
  combine node292 (move 3 (point 1))
private theorem node294 : Cert [(0,3), (1,3), (1,3), (3,3), (3,3), (3,4)] 6 :=
  combine node293 (move 3 node1)
private theorem node295 : Cert [(0,4), (1,4), (1,4), (3,4), (3,4), (3,4)] 8 :=
  ask [(0,4), (1,4), (1,4), (3,4), (3,4), (3,4)] 4 3 node289 node294
private theorem node296 : Cert [(0,2), (2,2), (2,2), (2,3)] 3 :=
  combine node54 (move 2 node1)
private theorem node297 : Cert [(0,3), (2,3), (2,3), (2,3)] 4 :=
  ask [(0,3), (2,3), (2,3), (2,3)] 2 2 node52 node296
private theorem node298 : Cert [(0,0), (0,3), (2,3), (2,3), (2,3)] 4 :=
  combine (point 1) node297
private theorem node299 : Cert [(0,3), (0,3), (2,3), (2,3), (2,3)] 6 :=
  ask [(0,3), (0,3), (2,3), (2,3), (2,3)] 0 0 (move 1 node151) node298
private theorem node300 : Cert [(0,2), (4,7), (4,7), (6,7), (6,7), (6,7)] 8 :=
  combine node13 (move 4 node299)
private theorem node301 : Cert [(0,7), (4,7), (4,7), (6,7), (6,7), (6,7)] 9 :=
  ask [(0,7), (4,7), (4,7), (6,7), (6,7), (6,7)] 0 2 (move 3 node295) node300
private theorem node302 : Cert [(0,0), (0,7), (4,7), (4,7), (6,7), (6,7), (6,7)] 9 :=
  combine (point 1) node301
private theorem node303 : Cert [(0,2), (0,2), (0,2), (2,2)] 4 :=
  combine node17 (move 2 (point 1))
private theorem node304 : Cert [(0,2), (0,2), (0,2), (2,2), (2,2)] 4 :=
  combine node303 (move 2 (point 1))
private theorem node305 : Cert [(0,2), (0,2), (0,2), (2,2), (2,2), (2,2)] 4 :=
  combine node304 (move 2 (point 1))
private theorem node306 : Cert [(0,1), (0,1), (0,1), (1,1)] 2 :=
  combine node12 (move 1 (point 1))
private theorem node307 : Cert [(0,1), (0,1), (0,1), (1,1), (1,2), (1,2)] 4 :=
  combine node306 (move 1 node6)
private theorem node308 : Cert [(0,2), (0,2), (0,2), (1,2), (1,2), (1,2)] 5 :=
  ask [(0,2), (0,2), (0,2), (1,2), (1,2), (1,2)] 3 1 node305 node307
private theorem node309 : Cert [(0,0), (0,3), (0,3), (2,3), (2,3), (2,3)] 6 :=
  combine (point 1) node299
private theorem node310 : Cert [(0,3), (0,3), (0,3), (2,3), (2,3), (2,3)] 7 :=
  ask [(0,3), (0,3), (0,3), (2,3), (2,3), (2,3)] 0 0 (move 1 node308) node309
private theorem node311 : Cert [(0,1), (2,5), (2,5), (4,5), (4,5), (4,5)] 7 :=
  combine node1 (move 2 node299)
private theorem node312 : Cert [(0,5), (2,5), (2,5), (4,5), (4,5), (4,5)] 8 :=
  ask [(0,5), (2,5), (2,5), (4,5), (4,5), (4,5)] 0 1 (move 2 node310) node311
private theorem node313 : Cert [(0,2), (5,8), (5,8), (7,8), (7,8), (7,8)] 8 :=
  combine node13 (move 5 node299)
private theorem node314 : Cert [(0,8), (5,8), (5,8), (7,8), (7,8), (7,8)] 9 :=
  ask [(0,8), (5,8), (5,8), (7,8), (7,8), (7,8)] 0 2 (move 3 node312) node313
private theorem node315 : Cert [(0,0), (0,8), (5,8), (5,8), (7,8), (7,8), (7,8)] 9 :=
  combine (point 1) node314
private theorem node316 : Cert [(0,1), (0,8), (5,8), (5,8), (7,8), (7,8), (7,8)] 10 :=
  ask [(0,1), (0,8), (5,8), (5,8), (7,8), (7,8), (7,8)] 0 0 (move 1 node302) node315
private theorem node317 : Cert [(0,0), (0,0), (0,2)] 2 :=
  combine (point 1) node14
private theorem node318 : Cert [(0,1), (0,6), (5,6), (6,6), (6,6), (6,8)] 7 :=
  combine node207 (move 6 node317)
private theorem node319 : Cert [(0,1), (0,3)] 3 :=
  ask [(0,1), (0,3)] 0 0 (move 1 node14) node21
private theorem node320 : Cert [(0,0), (0,1), (0,3)] 3 :=
  combine (point 1) node319
private theorem node321 : Cert [(0,0), (0,0), (0,1), (0,3)] 3 :=
  combine (point 1) node320
private theorem node322 : Cert [(0,1), (0,5), (5,5), (5,5), (5,6), (5,8)] 7 :=
  combine node93 (move 5 node321)
private theorem node323 : Cert [(0,1), (0,6), (5,6), (5,6), (5,6), (5,8)] 8 :=
  ask [(0,1), (0,6), (5,6), (5,6), (5,6), (5,8)] 3 5 node318 node322
private theorem node324 : Cert [(0,1), (0,6), (5,6), (5,6), (5,6), (5,8), (8,8)] 8 :=
  combine node323 (move 8 (point 1))
private theorem node325 : Cert [(0,5), (4,5), (5,5), (5,5), (5,6), (5,6)] 6 :=
  combine node167 (move 5 node6)
private theorem node326 : Cert [(0,1), (0,2), (0,2)] 4 :=
  ask [(0,1), (0,2), (0,2)] 0 0 (move 1 node7) node16
private theorem node327 : Cert [(0,4), (4,4), (4,4), (4,5), (4,6), (4,6)] 7 :=
  combine node168 (move 4 node326)
private theorem node328 : Cert [(0,5), (4,5), (4,5), (4,5), (4,6), (4,6)] 8 :=
  ask [(0,5), (4,5), (4,5), (4,5), (4,6), (4,6)] 2 4 node325 node327
private theorem node329 : Cert [(0,0), (0,5), (4,5), (4,5), (4,5), (4,6), (4,6)] 8 :=
  combine (point 1) node328
private theorem node330 : Cert [(0,3), (2,3), (3,3), (3,3), (3,4), (3,4)] 5 :=
  combine node52 (move 3 node6)
private theorem node331 : Cert [(0,2), (2,2), (2,2), (2,3), (2,4), (2,4)] 6 :=
  combine node54 (move 2 node326)
private theorem node332 : Cert [(0,3), (2,3), (2,3), (2,3), (2,4), (2,4)] 7 :=
  ask [(0,3), (2,3), (2,3), (2,3), (2,4), (2,4)] 2 2 node330 node331
private theorem node333 : Cert [(0,0), (0,1), (0,2), (0,2)] 4 :=
  combine (point 1) node326
private theorem node334 : Cert [(0,0), (0,0), (0,1), (0,2), (0,2)] 4 :=
  combine (point 1) node333
private theorem node335 : Cert [(0,1), (0,1), (0,1), (0,2), (0,2)] 5 :=
  ask [(0,1), (0,1), (0,1), (0,2), (0,2)] 1 0 node235 node334
private theorem node336 : Cert [(0,2), (5,6), (5,6), (5,6), (5,7), (5,7)] 7 :=
  combine node13 (move 5 node335)
private theorem node337 : Cert [(0,6), (5,6), (5,6), (5,6), (5,7), (5,7)] 8 :=
  ask [(0,6), (5,6), (5,6), (5,6), (5,7), (5,7)] 0 2 (move 3 node332) node336
private theorem node338 : Cert [(0,0), (0,6), (5,6), (5,6), (5,6), (5,7), (5,7)] 8 :=
  combine (point 1) node337
private theorem node339 : Cert [(0,1), (0,6), (5,6), (5,6), (5,6), (5,7), (5,7)] 9 :=
  ask [(0,1), (0,6), (5,6), (5,6), (5,6), (5,7), (5,7)] 0 0 (move 1 node329) node338
private theorem node340 : Cert [(0,1), (0,6), (5,6), (5,6), (5,6), (5,8), (5,8)] 10 :=
  ask [(0,1), (0,6), (5,6), (5,6), (5,6), (5,8), (5,8)] 6 7 node324 node339
private theorem node341 : Cert [(0,1), (0,8), (5,8), (5,8), (5,8), (5,8), (5,8)] 11 :=
  ask [(0,1), (0,8), (5,8), (5,8), (5,8), (5,8), (5,8)] 4 6 node316 node340
private theorem node342 : Cert [(0,8), (0,8), (5,8), (5,8), (5,8), (5,8), (5,8)] 12 :=
  ask [(0,8), (0,8), (5,8), (5,8), (5,8), (5,8), (5,8)] 0 1 (move 2 node279) node341
private theorem node343 : Cert [(0,6), (4,6), (4,6), (4,6), (6,6)] 7 :=
  combine node123 (move 6 (point 1))
private theorem node344 : Cert [(0,6), (4,6), (4,6), (4,6), (6,6), (6,6)] 7 :=
  combine node343 (move 6 (point 1))
private theorem node345 : Cert [(0,5), (4,5), (5,5), (5,5), (5,5)] 4 :=
  combine node167 (move 5 (point 1))
private theorem node346 : Cert [(0,4), (4,4), (4,4), (4,5), (4,5)] 5 :=
  combine node168 (move 4 node6)
private theorem node347 : Cert [(0,5), (4,5), (4,5), (4,5), (4,5)] 6 :=
  ask [(0,5), (4,5), (4,5), (4,5), (4,5)] 2 4 node345 node346
private theorem node348 : Cert [(0,5), (4,5), (4,5), (4,5), (4,5), (6,6)] 6 :=
  combine node347 (move 6 (point 1))
private theorem node349 : Cert [(0,5), (4,5), (4,5), (5,5)] 5 :=
  combine node77 (move 5 (point 1))
private theorem node350 : Cert [(0,5), (4,5), (4,5), (5,5), (5,5)] 5 :=
  combine node349 (move 5 (point 1))
private theorem node351 : Cert [(0,5), (4,5), (4,5), (5,5), (5,5), (5,5)] 5 :=
  combine node350 (move 5 (point 1))
private theorem node352 : Cert [(0,4), (4,4), (4,4), (4,4)] 3 :=
  combine node168 (move 4 (point 1))
private theorem node353 : Cert [(0,4), (4,4), (4,4), (4,4), (4,5), (4,5)] 5 :=
  combine node352 (move 4 node6)
private theorem node354 : Cert [(0,5), (4,5), (4,5), (4,5), (4,5), (4,5)] 6 :=
  ask [(0,5), (4,5), (4,5), (4,5), (4,5), (4,5)] 3 4 node351 node353
private theorem node355 : Cert [(0,5), (4,5), (4,5), (4,5), (4,5), (4,6)] 7 :=
  ask [(0,5), (4,5), (4,5), (4,5), (4,5), (4,6)] 5 5 node348 node354
private theorem node356 : Cert [(0,6), (4,6), (4,6), (4,6), (4,6), (4,6)] 8 :=
  ask [(0,6), (4,6), (4,6), (4,6), (4,6), (4,6)] 4 5 node344 node355
private theorem node357 : Cert [(0,3), (3,3), (3,6), (3,6), (3,6), (3,6)] 8 :=
  combine node42 (move 3 node26)
private theorem node358 : Cert [(0,6), (3,6), (3,6), (3,6), (3,6), (3,6)] 9 :=
  ask [(0,6), (3,6), (3,6), (3,6), (3,6), (3,6)] 1 3 node356 node357
private theorem node359 : Cert [(0,2), (5,11), (8,11), (8,11), (8,11), (8,11), (8,11)] 11 :=
  combine node13 (move 5 node358)
private theorem node360 : Cert [(0,0), (0,0), (0,2), (0,2), (0,2)] 4 :=
  combine (point 1) node18
private theorem node361 : Cert [(0,2), (0,2), (0,2), (0,2), (0,2)] 5 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,2)] 1 0 node236 node360
private theorem node362 : Cert [(0,0), (0,3), (0,3), (0,3), (0,3)] 6 :=
  combine (point 1) node26
private theorem node363 : Cert [(0,3), (0,3), (0,3), (0,3), (0,3)] 7 :=
  ask [(0,3), (0,3), (0,3), (0,3), (0,3)] 0 0 (move 1 node361) node362
private theorem node364 : Cert [(0,2), (0,4), (8,11), (8,11), (8,11), (8,11), (8,11)] 11 :=
  combine node175 (move 8 node363)
private theorem node365 : Cert [(0,2), (0,11), (8,11), (8,11), (8,11), (8,11), (8,11)] 12 :=
  ask [(0,2), (0,11), (8,11), (8,11), (8,11), (8,11), (8,11)] 1 4 node359 node364
private theorem node366 : Cert [(0,11), (0,11), (8,11), (8,11), (8,11), (8,11), (8,11)] 13 :=
  ask [(0,11), (0,11), (8,11), (8,11), (8,11), (8,11), (8,11)] 0 2 (move 3 node342) node365
private theorem node367 : Cert [(0,7), (0,7), (5,7), (8,11), (8,11), (8,11), (8,11)] 13 :=
  combine node187 (move 8 node26)
private theorem node368 : Cert [(0,11), (0,11), (5,11), (8,11), (8,11), (8,11), (8,11)] 14 :=
  ask [(0,11), (0,11), (5,11), (8,11), (8,11), (8,11), (8,11)] 2 7 node366 node367
private theorem node369 : Cert [(0,12), (0,12), (5,12), (8,12), (8,12), (8,12), (8,12)] 15 :=
  ask [(0,12), (0,12), (5,12), (8,12), (8,12), (8,12), (8,12)] 6 11 node233 node368
private theorem node370 : Cert [(0,2), (0,2), (3,5), (3,5)] 6 :=
  combine node15 (move 3 node15)
private theorem node371 : Cert [(0,5), (0,5), (3,5), (3,5)] 7 :=
  ask [(0,5), (0,5), (3,5), (3,5)] 1 2 node172 node370
private theorem node372 : Cert [(0,5), (0,5), (3,5), (3,5), (6,10), (6,10), (6,10)] 13 :=
  combine node371 (move 6 node31)
private theorem node373 : Cert [(0,5), (0,5), (4,5), (5,5), (5,5), (5,10), (9,10)] 10 :=
  combine node256 (move 5 node165)
private theorem node374 : Cert [(0,4), (0,4), (4,4), (4,4), (4,5), (4,10), (9,10)] 10 :=
  combine node258 (move 4 node207)
private theorem node375 : Cert [(0,5), (0,5), (4,5), (4,5), (4,5), (4,10), (9,10)] 11 :=
  ask [(0,5), (0,5), (4,5), (4,5), (4,5), (4,10), (9,10)] 3 4 node373 node374
private theorem node376 : Cert [(0,1), (0,1), (4,6)] 4 :=
  combine node6 (move 4 node13)
private theorem node377 : Cert [(0,1), (1,1), (1,3)] 3 :=
  combine node1 (move 1 node14)
private theorem node378 : Cert [(0,0), (0,0), (0,3)] 2 :=
  combine (point 1) node21
private theorem node379 : Cert [(0,1), (0,1), (0,3)] 4 :=
  ask [(0,1), (0,1), (0,3)] 1 0 node377 node378
private theorem node380 : Cert [(0,1), (0,1), (0,6)] 5 :=
  ask [(0,1), (0,1), (0,6)] 2 3 node376 node379
private theorem node381 : Cert [(0,1), (0,1), (0,6), (6,6)] 5 :=
  combine node380 (move 6 (point 1))
private theorem node382 : Cert [(0,1), (0,1), (3,5)] 4 :=
  combine node6 (move 3 node13)
private theorem node383 : Cert [(0,1), (0,1), (0,2)] 3 :=
  ask [(0,1), (0,1), (0,2)] 1 0 node74 node317
private theorem node384 : Cert [(0,1), (0,1), (0,5)] 5 :=
  ask [(0,1), (0,1), (0,5)] 2 2 node382 node383
private theorem node385 : Cert [(0,1), (0,1), (0,5), (5,5)] 5 :=
  combine node384 (move 5 (point 1))
private theorem node386 : Cert [(0,1), (0,1), (0,6), (5,6)] 6 :=
  ask [(0,1), (0,1), (0,6), (5,6)] 3 5 node381 node385
private theorem node387 : Cert [(0,2), (4,7)] 4 :=
  combine node13 (move 4 node20)
private theorem node388 : Cert [(0,2), (0,3)] 4 :=
  ask [(0,2), (0,3)] 0 0 (move 1 node55) node21
private theorem node389 : Cert [(0,2), (0,7)] 5 :=
  ask [(0,2), (0,7)] 1 3 node387 node388
private theorem node390 : Cert [(0,2), (0,7), (7,7)] 5 :=
  combine node389 (move 7 (point 1))
private theorem node391 : Cert [(0,2), (0,6)] 5 :=
  ask [(0,2), (0,6)] 1 3 node71 node388
private theorem node392 : Cert [(0,2), (0,6), (6,6)] 5 :=
  combine node391 (move 6 (point 1))
private theorem node393 : Cert [(0,2), (0,7), (6,7)] 6 :=
  ask [(0,2), (0,7), (6,7)] 2 6 node390 node392
private theorem node394 : Cert [(0,0), (0,2), (0,7), (6,7)] 6 :=
  combine (point 1) node393
private theorem node395 : Cert [(0,2), (0,2), (0,7), (6,7)] 7 :=
  ask [(0,2), (0,2), (0,7), (6,7)] 0 0 (move 1 node386) node394
private theorem node396 : Cert [(0,3), (0,3), (3,3), (3,5), (3,5), (3,10), (9,10)] 11 :=
  combine node262 (move 3 node395)
private theorem node397 : Cert [(0,5), (0,5), (3,5), (3,5), (3,5), (3,10), (9,10)] 12 :=
  ask [(0,5), (0,5), (3,5), (3,5), (3,5), (3,10), (9,10)] 2 3 node375 node396
private theorem node398 : Cert [(0,2), (1,2), (2,2), (2,2), (2,3)] 4 :=
  combine node145 (move 2 node11)
private theorem node399 : Cert [(0,0), (0,1), (0,2)] 3 :=
  combine (point 1) node55
private theorem node400 : Cert [(0,0), (0,0), (0,1), (0,2)] 3 :=
  combine (point 1) node399
private theorem node401 : Cert [(0,1), (1,1), (1,1), (1,2), (1,3)] 4 :=
  combine node1 (move 1 node400)
private theorem node402 : Cert [(0,2), (1,2), (1,2), (1,2), (1,3)] 5 :=
  ask [(0,2), (1,2), (1,2), (1,2), (1,3)] 2 1 node398 node401
private theorem node403 : Cert [(0,3), (1,3), (1,3), (1,3), (1,3)] 6 :=
  ask [(0,3), (1,3), (1,3), (1,3), (1,3)] 3 2 node293 node402
private theorem node404 : Cert [(0,1), (3,5), (3,5), (3,5), (3,5)] 6 :=
  combine node1 (move 3 node19)
private theorem node405 : Cert [(0,5), (3,5), (3,5), (3,5), (3,5)] 7 :=
  ask [(0,5), (3,5), (3,5), (3,5), (3,5)] 0 1 (move 2 node403) node404
private theorem node406 : Cert [(0,5), (3,5), (3,5), (3,5), (3,5), (6,8), (6,8)] 10 :=
  combine node405 (move 6 node15)
private theorem node407 : Cert [(0,1), (1,1), (1,3), (1,3)] 4 :=
  combine node1 (move 1 node16)
private theorem node408 : Cert [(0,3), (1,3), (1,3), (1,3)] 5 :=
  ask [(0,3), (1,3), (1,3), (1,3)] 1 1 node297 node407
private theorem node409 : Cert [(0,3), (1,3), (1,3), (1,3), (3,3), (3,3), (3,6)] 7 :=
  combine node408 (move 3 node378)
private theorem node410 : Cert [(0,1), (0,4)] 4 :=
  ask [(0,1), (0,4)] 0 0 (move 1 node21) node28
private theorem node411 : Cert [(0,0), (0,1), (0,4)] 4 :=
  combine (point 1) node410
private theorem node412 : Cert [(0,0), (0,0), (0,1), (0,4)] 4 :=
  combine (point 1) node411
private theorem node413 : Cert [(0,0), (0,0), (0,0), (0,1), (0,4)] 4 :=
  combine (point 1) node412
private theorem node414 : Cert [(0,1), (0,1), (1,1), (1,1), (1,1), (1,2), (1,5)] 6 :=
  combine node6 (move 1 node413)
private theorem node415 : Cert [(0,1), (1,1), (1,2), (1,5)] 5 :=
  combine node1 (move 1 node411)
private theorem node416 : Cert [(0,2), (0,5)] 5 :=
  ask [(0,2), (0,5)] 0 0 (move 1 node410) node92
private theorem node417 : Cert [(0,0), (0,2), (0,5)] 5 :=
  combine (point 1) node416
private theorem node418 : Cert [(0,0), (0,0), (0,2), (0,5)] 5 :=
  combine (point 1) node417
private theorem node419 : Cert [(0,1), (0,1), (0,2), (0,5)] 6 :=
  ask [(0,1), (0,1), (0,2), (0,5)] 1 0 node415 node418
private theorem node420 : Cert [(0,0), (0,1), (0,1), (0,2), (0,5)] 6 :=
  combine (point 1) node419
private theorem node421 : Cert [(0,0), (0,0), (0,1), (0,1), (0,2), (0,5)] 6 :=
  combine (point 1) node420
private theorem node422 : Cert [(0,0), (0,0), (0,0), (0,1), (0,1), (0,2), (0,5)] 6 :=
  combine (point 1) node421
private theorem node423 : Cert [(0,1), (0,1), (0,1), (0,1), (0,1), (0,2), (0,5)] 7 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,1), (0,2), (0,5)] 2 0 node414 node422
private theorem node424 : Cert [(0,1), (0,1), (1,1), (1,1), (1,2), (1,5)] 6 :=
  combine node6 (move 1 node412)
private theorem node425 : Cert [(0,1), (0,2), (4,5)] 4 :=
  combine node55 (move 4 node1)
private theorem node426 : Cert [(0,0), (0,2), (0,3)] 4 :=
  combine (point 1) node388
private theorem node427 : Cert [(0,1), (0,2), (0,3)] 5 :=
  ask [(0,1), (0,2), (0,3)] 0 0 (move 1 node399) node426
private theorem node428 : Cert [(0,1), (0,2), (0,5)] 6 :=
  ask [(0,1), (0,2), (0,5)] 2 3 node425 node427
private theorem node429 : Cert [(0,0), (0,1), (0,2), (0,5)] 6 :=
  combine (point 1) node428
private theorem node430 : Cert [(0,0), (0,0), (0,1), (0,2), (0,5)] 6 :=
  combine (point 1) node429
private theorem node431 : Cert [(0,0), (0,0), (0,0), (0,1), (0,2), (0,5)] 6 :=
  combine (point 1) node430
private theorem node432 : Cert [(0,1), (0,1), (0,1), (0,1), (0,2), (0,5)] 7 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,2), (0,5)] 2 0 node424 node431
private theorem node433 : Cert [(0,0), (1,2), (1,2), (1,2), (1,2), (1,3), (1,6)] 7 :=
  combine (point 1) (move 1 node432)
private theorem node434 : Cert [(0,2), (1,2), (1,2), (1,2), (1,2), (1,3), (1,6)] 8 :=
  ask [(0,2), (1,2), (1,2), (1,2), (1,2), (1,3), (1,6)] 0 0 (move 1 node423) node433
private theorem node435 : Cert [(0,3), (1,3), (1,3), (1,3), (1,3), (1,3), (1,6)] 9 :=
  ask [(0,3), (1,3), (1,3), (1,3), (1,3), (1,3), (1,6)] 4 2 node409 node434
private theorem node436 : Cert [(0,2), (1,2), (1,2), (1,2), (1,2), (4,5)] 5 :=
  combine node236 (move 4 node1)
private theorem node437 : Cert [(0,0), (0,0), (0,0), (0,1)] 1 :=
  combine (point 1) node11
private theorem node438 : Cert [(0,1), (0,1), (1,1), (1,1), (1,1), (1,2)] 3 :=
  combine node6 (move 1 node437)
private theorem node439 : Cert [(0,0), (0,1), (0,1), (0,2)] 3 :=
  combine (point 1) node383
private theorem node440 : Cert [(0,0), (0,0), (0,1), (0,1), (0,2)] 3 :=
  combine (point 1) node439
private theorem node441 : Cert [(0,0), (0,0), (0,0), (0,1), (0,1), (0,2)] 3 :=
  combine (point 1) node440
private theorem node442 : Cert [(0,1), (0,1), (0,1), (0,1), (0,1), (0,2)] 4 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,1), (0,2)] 2 0 node438 node441
private theorem node443 : Cert [(0,0), (0,0), (0,0), (0,1), (0,2)] 3 :=
  combine (point 1) node400
private theorem node444 : Cert [(0,1), (0,1), (0,1), (0,1), (0,2)] 4 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,2)] 2 0 node150 node443
private theorem node445 : Cert [(0,0), (1,2), (1,2), (1,2), (1,2), (1,3)] 4 :=
  combine (point 1) (move 1 node444)
private theorem node446 : Cert [(0,2), (1,2), (1,2), (1,2), (1,2), (1,3)] 5 :=
  ask [(0,2), (1,2), (1,2), (1,2), (1,2), (1,3)] 0 0 (move 1 node442) node445
private theorem node447 : Cert [(0,2), (1,2), (1,2), (1,2), (1,2), (1,5)] 6 :=
  ask [(0,2), (1,2), (1,2), (1,2), (1,2), (1,5)] 5 3 node436 node446
private theorem node448 : Cert [(0,2), (0,2), (2,2), (2,5)] 5 :=
  combine node15 (move 2 node21)
private theorem node449 : Cert [(0,0), (0,0), (0,4)] 3 :=
  combine (point 1) node28
private theorem node450 : Cert [(0,1), (1,1), (1,1), (1,5)] 4 :=
  combine node1 (move 1 node449)
private theorem node451 : Cert [(0,0), (0,1), (0,5)] 4 :=
  combine (point 1) node93
private theorem node452 : Cert [(0,0), (0,0), (0,1), (0,5)] 4 :=
  combine (point 1) node451
private theorem node453 : Cert [(0,1), (0,1), (0,1), (0,5)] 5 :=
  ask [(0,1), (0,1), (0,1), (0,5)] 1 0 node450 node452
private theorem node454 : Cert [(0,2), (0,2), (0,2), (0,5)] 6 :=
  ask [(0,2), (0,2), (0,2), (0,5)] 2 1 node448 node453
private theorem node455 : Cert [(0,0), (0,2), (0,2), (0,2), (0,5)] 6 :=
  combine (point 1) node454
private theorem node456 : Cert [(0,0), (0,0), (0,2), (0,2), (0,2), (0,5)] 6 :=
  combine (point 1) node455
private theorem node457 : Cert [(0,2), (0,2), (0,2), (0,2), (0,2), (0,5)] 7 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,2), (0,5)] 1 0 node447 node456
private theorem node458 : Cert [(0,1), (3,5), (3,5), (3,5), (3,5), (3,5), (3,8)] 8 :=
  combine node1 (move 3 node457)
private theorem node459 : Cert [(0,5), (3,5), (3,5), (3,5), (3,5), (3,5), (3,8)] 10 :=
  ask [(0,5), (3,5), (3,5), (3,5), (3,5), (3,5), (3,8)] 0 1 (move 2 node435) node458
private theorem node460 : Cert [(0,5), (3,5), (3,5), (3,5), (3,5), (3,8), (3,8)] 11 :=
  ask [(0,5), (3,5), (3,5), (3,5), (3,5), (3,8), (3,8)] 5 5 node406 node459
private theorem node461 : Cert [(0,2), (0,2), (2,2), (2,5), (2,5)] 7 :=
  combine node15 (move 2 node23)
private theorem node462 : Cert [(0,0), (0,0), (0,4), (0,4)] 5 :=
  combine (point 1) node30
private theorem node463 : Cert [(0,1), (1,1), (1,1), (1,5), (1,5)] 6 :=
  combine node1 (move 1 node462)
private theorem node464 : Cert [(0,1), (2,5), (2,5)] 5 :=
  combine node1 (move 2 node22)
private theorem node465 : Cert [(0,1), (0,5), (0,5)] 6 :=
  ask [(0,1), (0,5), (0,5)] 1 1 node464 node384
private theorem node466 : Cert [(0,0), (0,1), (0,5), (0,5)] 6 :=
  combine (point 1) node465
private theorem node467 : Cert [(0,0), (0,0), (0,1), (0,5), (0,5)] 6 :=
  combine (point 1) node466
private theorem node468 : Cert [(0,1), (0,1), (0,1), (0,5), (0,5)] 7 :=
  ask [(0,1), (0,1), (0,1), (0,5), (0,5)] 1 0 node463 node467
private theorem node469 : Cert [(0,2), (0,2), (0,2), (0,5), (0,5)] 8 :=
  ask [(0,2), (0,2), (0,2), (0,5), (0,5)] 2 1 node461 node468
private theorem node470 : Cert [(0,2), (0,2), (3,5), (3,5), (3,5), (3,8), (3,8)] 11 :=
  combine node15 (move 3 node469)
private theorem node471 : Cert [(0,5), (0,5), (3,5), (3,5), (3,5), (3,8), (3,8)] 12 :=
  ask [(0,5), (0,5), (3,5), (3,5), (3,5), (3,8), (3,8)] 1 2 node460 node470
private theorem node472 : Cert [(0,5), (0,5), (3,5), (3,5), (3,5), (3,10), (3,10)] 13 :=
  ask [(0,5), (0,5), (3,5), (3,5), (3,5), (3,10), (3,10)] 6 8 node397 node471
private theorem node473 : Cert [(0,5), (0,5), (3,5), (3,5), (3,10), (3,10), (3,10)] 14 :=
  ask [(0,5), (0,5), (3,5), (3,5), (3,10), (3,10), (3,10)] 4 5 node372 node472
private theorem node474 : Cert [(0,3), (2,3), (2,3), (5,8), (6,8)] 8 :=
  combine node45 (move 5 node70)
private theorem node475 : Cert [(0,3), (2,3), (2,3), (4,4)] 4 :=
  combine node45 (move 4 (point 1))
private theorem node476 : Cert [(0,3), (2,3), (2,3), (2,4)] 5 :=
  ask [(0,3), (2,3), (2,3), (2,4)] 3 3 node475 node297
private theorem node477 : Cert [(0,3), (2,3), (2,3), (2,4), (6,8)] 7 :=
  combine node476 (move 6 node13)
private theorem node478 : Cert [(0,3), (2,3), (2,3), (2,8), (6,8)] 9 :=
  ask [(0,3), (2,3), (2,3), (2,8), (6,8)] 3 4 node474 node477
private theorem node479 : Cert [(0,3), (2,3), (2,3), (2,8), (6,8), (8,8)] 9 :=
  combine node478 (move 8 (point 1))
private theorem node480 : Cert [(0,3), (2,3), (2,3), (5,7), (6,7), (6,7)] 7 :=
  combine node45 (move 5 node75)
private theorem node481 : Cert [(0,3), (2,3), (2,3), (2,4), (6,7), (6,7)] 7 :=
  combine node476 (move 6 node6)
private theorem node482 : Cert [(0,3), (2,3), (2,3), (2,7), (6,7), (6,7)] 8 :=
  ask [(0,3), (2,3), (2,3), (2,7), (6,7), (6,7)] 3 4 node480 node481
private theorem node483 : Cert [(0,3), (2,3), (2,3), (2,8), (6,8), (6,8)] 10 :=
  ask [(0,3), (2,3), (2,3), (2,8), (6,8), (6,8)] 5 7 node479 node482
private theorem node484 : Cert [(0,1), (0,1), (3,4)] 3 :=
  combine node6 (move 3 node1)
private theorem node485 : Cert [(0,1), (0,1), (0,4)] 4 :=
  ask [(0,1), (0,1), (0,4)] 2 2 node484 node383
private theorem node486 : Cert [(0,2), (0,2), (0,5)] 6 :=
  ask [(0,2), (0,2), (0,5)] 0 0 (move 1 node485) node417
private theorem node487 : Cert [(0,0), (0,2), (0,2), (0,5)] 6 :=
  combine (point 1) node486
private theorem node488 : Cert [(0,3), (2,3), (3,3), (3,5), (3,5), (3,8)] 9 :=
  combine node50 (move 3 node487)
private theorem node489 : Cert [(0,3), (4,6)] 4 :=
  combine node20 (move 4 node13)
private theorem node490 : Cert [(0,3), (0,6)] 5 :=
  ask [(0,3), (0,6)] 1 3 node489 node22
private theorem node491 : Cert [(0,0), (0,3), (0,6)] 5 :=
  combine (point 1) node490
private theorem node492 : Cert [(0,3), (0,3), (0,6)] 7 :=
  ask [(0,3), (0,3), (0,6)] 0 0 (move 1 node486) node491
private theorem node493 : Cert [(0,0), (0,3), (0,3), (0,6)] 7 :=
  combine (point 1) node492
private theorem node494 : Cert [(0,0), (0,0), (0,3), (0,3), (0,6)] 7 :=
  combine (point 1) node493
private theorem node495 : Cert [(0,2), (2,2), (2,2), (2,5), (2,5), (2,8)] 9 :=
  combine node13 (move 2 node494)
private theorem node496 : Cert [(0,3), (2,3), (2,3), (2,5), (2,5), (2,8)] 10 :=
  ask [(0,3), (2,3), (2,3), (2,5), (2,5), (2,8)] 2 2 node488 node495
private theorem node497 : Cert [(0,3), (2,3), (2,3), (2,8), (2,8), (2,8)] 11 :=
  ask [(0,3), (2,3), (2,3), (2,8), (2,8), (2,8)] 4 5 node483 node496
private theorem node498 : Cert [(0,1), (4,7), (6,7), (6,7), (6,12), (6,12), (6,12)] 12 :=
  combine node1 (move 4 node497)
private theorem node499 : Cert [(0,1), (0,1), (2,6), (2,6), (2,6)] 8 :=
  combine node6 (move 2 node31)
private theorem node500 : Cert [(0,0), (0,0), (0,5), (4,5)] 4 :=
  combine (point 1) node205
private theorem node501 : Cert [(0,1), (1,1), (1,1), (1,6), (5,6)] 5 :=
  combine node1 (move 1 node500)
private theorem node502 : Cert [(0,0), (0,1), (0,6), (5,6)] 5 :=
  combine (point 1) node207
private theorem node503 : Cert [(0,0), (0,0), (0,1), (0,6), (5,6)] 5 :=
  combine (point 1) node502
private theorem node504 : Cert [(0,1), (0,1), (0,1), (0,6), (5,6)] 6 :=
  ask [(0,1), (0,1), (0,1), (0,6), (5,6)] 1 0 node501 node503
private theorem node505 : Cert [(0,1), (0,1), (0,1), (2,4), (2,4)] 5 :=
  combine node12 (move 2 node15)
private theorem node506 : Cert [(0,1), (0,1), (0,1), (0,1), (3,4)] 4 :=
  combine node9 (move 3 node1)
private theorem node507 : Cert [(0,1), (0,1), (0,1), (0,1), (0,4)] 5 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,4)] 4 2 node506 node444
private theorem node508 : Cert [(0,1), (0,1), (0,1), (0,4), (0,4)] 6 :=
  ask [(0,1), (0,1), (0,1), (0,4), (0,4)] 3 1 node505 node507
private theorem node509 : Cert [(0,1), (0,1), (0,1), (0,6), (0,6)] 7 :=
  ask [(0,1), (0,1), (0,1), (0,6), (0,6)] 4 4 node504 node508
private theorem node510 : Cert [(0,1), (0,1), (0,6), (0,6), (0,6)] 9 :=
  ask [(0,1), (0,1), (0,6), (0,6), (0,6)] 2 1 node499 node509
private theorem node511 : Cert [(0,1), (0,3), (6,7), (6,7), (6,12), (6,12), (6,12)] 12 :=
  combine node319 (move 6 node510)
private theorem node512 : Cert [(0,1), (0,7), (6,7), (6,7), (6,12), (6,12), (6,12)] 13 :=
  ask [(0,1), (0,7), (6,7), (6,7), (6,12), (6,12), (6,12)] 1 3 node498 node511
private theorem node513 : Cert [(0,1), (2,6), (2,6), (2,6)] 7 :=
  combine node1 (move 2 node31)
private theorem node514 : Cert [(0,1), (0,1), (2,4), (2,4)] 5 :=
  combine node6 (move 2 node15)
private theorem node515 : Cert [(0,1), (1,1), (1,1), (1,4)] 3 :=
  combine node1 (move 1 node378)
private theorem node516 : Cert [(0,1), (0,1), (0,1), (0,4)] 5 :=
  ask [(0,1), (0,1), (0,1), (0,4)] 1 0 node515 node412
private theorem node517 : Cert [(0,1), (0,1), (0,4), (0,4)] 6 :=
  ask [(0,1), (0,1), (0,4), (0,4)] 2 1 node514 node516
private theorem node518 : Cert [(0,1), (0,1), (0,6), (0,6)] 7 :=
  ask [(0,1), (0,1), (0,6), (0,6)] 3 4 node386 node517
private theorem node519 : Cert [(0,1), (0,6), (0,6), (0,6)] 8 :=
  ask [(0,1), (0,6), (0,6), (0,6)] 1 1 node513 node518
private theorem node520 : Cert [(0,3), (0,3), (5,7)] 6 :=
  combine node22 (move 5 node13)
private theorem node521 : Cert [(0,2), (0,2), (0,3)] 5 :=
  ask [(0,2), (0,2), (0,3)] 0 0 (move 1 node383) node426
private theorem node522 : Cert [(0,3), (3,4)] 3 :=
  combine node20 (move 3 node1)
private theorem node523 : Cert [(0,3), (0,4)] 4 :=
  ask [(0,3), (0,4)] 1 2 node522 node15
private theorem node524 : Cert [(0,0), (0,3), (0,4)] 4 :=
  combine (point 1) node523
private theorem node525 : Cert [(0,3), (0,3), (0,4)] 6 :=
  ask [(0,3), (0,3), (0,4)] 0 0 (move 1 node521) node524
private theorem node526 : Cert [(0,3), (0,3), (0,7)] 7 :=
  ask [(0,3), (0,3), (0,7)] 2 4 node520 node525
private theorem node527 : Cert [(0,7), (0,7), (0,7)] 8 :=
  ask [(0,7), (0,7), (0,7)] 1 3 node111 node526
private theorem node528 : Cert [(0,0), (0,7), (0,7), (0,7)] 8 :=
  combine (point 1) node527
private theorem node529 : Cert [(0,2), (0,7), (0,7), (0,7)] 9 :=
  ask [(0,2), (0,7), (0,7), (0,7)] 0 0 (move 1 node519) node528
private theorem node530 : Cert [(0,0), (0,2), (0,7), (0,7), (0,7)] 9 :=
  combine (point 1) node529
private theorem node531 : Cert [(0,1), (0,5), (5,5), (5,7), (5,12), (5,12), (5,12)] 13 :=
  combine node93 (move 5 node530)
private theorem node532 : Cert [(0,1), (0,7), (5,7), (5,7), (5,12), (5,12), (5,12)] 14 :=
  ask [(0,1), (0,7), (5,7), (5,7), (5,12), (5,12), (5,12)] 2 5 node512 node531
private theorem node533 : Cert [(0,7), (0,7), (5,7), (5,7), (5,12), (5,12), (5,12)] 15 :=
  ask [(0,7), (0,7), (5,7), (5,7), (5,12), (5,12), (5,12)] 0 1 (move 2 node473) node532
private theorem node534 : Cert [(0,12), (0,12), (5,12), (5,12), (5,12), (5,12), (5,12)] 16 :=
  ask [(0,12), (0,12), (5,12), (5,12), (5,12), (5,12), (5,12)] 3 7 node369 node533
private theorem node535 : Cert [(0,3), (3,3), (3,5), (4,5)] 5 :=
  combine node42 (move 3 node145)
private theorem node536 : Cert [(0,5), (3,5), (3,5), (4,5)] 6 :=
  ask [(0,5), (3,5), (3,5), (4,5)] 1 3 node170 node535
private theorem node537 : Cert [(0,2), (2,2), (2,5), (4,5)] 5 :=
  combine node49 (move 2 node50)
private theorem node538 : Cert [(0,1), (1,1)] 1 :=
  combine node1 (move 1 (point 1))
private theorem node539 : Cert [(0,1), (1,1), (1,5), (4,5)] 5 :=
  combine node538 (move 1 node195)
private theorem node540 : Cert [(0,2), (1,2), (1,5), (4,5)] 6 :=
  ask [(0,2), (1,2), (1,5), (4,5)] 1 1 node537 node539
private theorem node541 : Cert [(0,5), (1,5), (1,5), (4,5)] 7 :=
  ask [(0,5), (1,5), (1,5), (4,5)] 1 2 node536 node540
private theorem node542 : Cert [(0,2), (0,2), (0,2), (5,10), (6,10), (6,10), (9,10)] 11 :=
  combine node17 (move 5 node541)
private theorem node543 : Cert [(0,2), (0,2), (2,2), (2,4)] 5 :=
  combine node15 (move 2 node14)
private theorem node544 : Cert [(0,2), (0,2), (0,2), (0,4)] 6 :=
  ask [(0,2), (0,2), (0,2), (0,4)] 2 1 node543 node516
private theorem node545 : Cert [(0,2), (0,2), (0,2), (0,4), (6,10), (6,10), (9,10)] 11 :=
  combine node544 (move 6 node182)
private theorem node546 : Cert [(0,2), (0,2), (0,2), (0,10), (6,10), (6,10), (9,10)] 12 :=
  ask [(0,2), (0,2), (0,2), (0,10), (6,10), (6,10), (9,10)] 3 4 node542 node545
private theorem node547 : Cert [(0,1), (1,5), (4,5), (4,5)] 5 :=
  combine node1 (move 1 node180)
private theorem node548 : Cert [(0,5), (1,5), (4,5), (4,5)] 6 :=
  ask [(0,5), (1,5), (4,5), (4,5)] 0 1 (move 2 node265) node547
private theorem node549 : Cert [(0,3), (0,3), (6,11), (7,11), (10,11), (10,11)] 10 :=
  combine node22 (move 6 node548)
private theorem node550 : Cert [(0,3), (0,3), (0,5)] 6 :=
  ask [(0,3), (0,3), (0,5)] 2 3 node253 node24
private theorem node551 : Cert [(0,3), (0,3), (0,5), (7,11), (10,11), (10,11)] 10 :=
  combine node550 (move 7 node180)
private theorem node552 : Cert [(0,3), (0,3), (0,11), (7,11), (10,11), (10,11)] 11 :=
  ask [(0,3), (0,3), (0,11), (7,11), (10,11), (10,11)] 2 5 node549 node551
private theorem node553 : Cert [(0,3), (0,3), (6,9), (7,9)] 8 :=
  combine node22 (move 6 node70)
private theorem node554 : Cert [(0,3), (0,3), (0,5), (7,9)] 8 :=
  combine node550 (move 7 node13)
private theorem node555 : Cert [(0,3), (0,3), (0,9), (7,9)] 9 :=
  ask [(0,3), (0,3), (0,9), (7,9)] 2 5 node553 node554
private theorem node556 : Cert [(0,3), (0,3), (0,9), (7,9), (9,9)] 9 :=
  combine node555 (move 9 (point 1))
private theorem node557 : Cert [(0,3), (0,3), (5,8), (7,8), (7,8)] 8 :=
  combine node22 (move 5 node45)
private theorem node558 : Cert [(0,3), (0,3), (0,4), (7,8), (7,8)] 8 :=
  combine node525 (move 7 node6)
private theorem node559 : Cert [(0,3), (0,3), (0,8), (7,8), (7,8)] 9 :=
  ask [(0,3), (0,3), (0,8), (7,8), (7,8)] 2 4 node557 node558
private theorem node560 : Cert [(0,3), (0,3), (0,9), (7,9), (7,9)] 10 :=
  ask [(0,3), (0,3), (0,9), (7,9), (7,9)] 4 8 node556 node559
private theorem node561 : Cert [(0,3), (0,3), (0,9), (7,9), (7,9), (10,11)] 11 :=
  combine node560 (move 10 node1)
private theorem node562 : Cert [(0,3), (0,3), (0,11), (7,11), (7,11), (10,11)] 12 :=
  ask [(0,3), (0,3), (0,11), (7,11), (7,11), (10,11)] 4 9 node552 node561
private theorem node563 : Cert [(0,0), (0,3), (0,3), (0,11), (7,11), (7,11), (10,11)] 12 :=
  combine (point 1) node562
private theorem node564 : Cert [(0,3), (0,3), (0,3), (0,11), (7,11), (7,11), (10,11)] 13 :=
  ask [(0,3), (0,3), (0,3), (0,11), (7,11), (7,11), (10,11)] 0 0 (move 1 node546) node563
private theorem node565 : Cert [(0,2), (0,2), (0,5), (0,5)] 7 :=
  ask [(0,2), (0,2), (0,5), (0,5)] 2 2 node370 node454
private theorem node566 : Cert [(0,3), (3,6), (3,6)] 6 :=
  combine node20 (move 3 node22)
private theorem node567 : Cert [(0,0), (0,2), (0,6)] 5 :=
  combine (point 1) node391
private theorem node568 : Cert [(0,2), (0,2), (0,6)] 6 :=
  ask [(0,2), (0,2), (0,6)] 0 0 (move 1 node384) node567
private theorem node569 : Cert [(0,3), (0,6), (0,6)] 7 :=
  ask [(0,3), (0,6), (0,6)] 1 2 node566 node568
private theorem node570 : Cert [(0,0), (0,3), (0,6), (0,6)] 7 :=
  combine (point 1) node569
private theorem node571 : Cert [(0,3), (0,3), (0,6), (0,6)] 8 :=
  ask [(0,3), (0,3), (0,6), (0,6)] 0 0 (move 1 node565) node570
private theorem node572 : Cert [(0,0), (0,3), (0,3), (0,6), (0,6)] 8 :=
  combine (point 1) node571
private theorem node573 : Cert [(0,3), (0,3), (0,3), (0,6), (0,6)] 9 :=
  ask [(0,3), (0,3), (0,3), (0,6), (0,6)] 0 0 (move 1 node469) node572
private theorem node574 : Cert [(0,3), (0,3), (0,3), (0,6), (0,6), (8,11), (10,11)] 12 :=
  combine node573 (move 8 node50)
private theorem node575 : Cert [(0,3), (3,3), (3,4)] 3 :=
  combine node42 (move 3 node1)
private theorem node576 : Cert [(0,2), (2,2), (2,4)] 4 :=
  combine node13 (move 2 node14)
private theorem node577 : Cert [(0,3), (2,3), (2,4)] 5 :=
  ask [(0,3), (2,3), (2,4)] 1 2 node575 node576
private theorem node578 : Cert [(0,0), (0,3), (2,3), (2,4)] 5 :=
  combine (point 1) node577
private theorem node579 : Cert [(0,2), (0,2), (2,2), (2,5), (4,5), (4,6)] 8 :=
  combine node15 (move 2 node578)
private theorem node580 : Cert [(0,2), (1,2), (1,3)] 4 :=
  ask [(0,2), (1,2), (1,3)] 1 1 node44 node377
private theorem node581 : Cert [(0,1), (0,1), (0,1), (3,5), (4,5), (4,6)] 6 :=
  combine node12 (move 3 node580)
private theorem node582 : Cert [(0,1), (0,1), (0,1), (0,2)] 4 :=
  ask [(0,1), (0,1), (0,1), (0,2)] 1 0 node154 node400
private theorem node583 : Cert [(0,1), (0,1), (0,1), (0,2), (4,5), (4,6)] 7 :=
  combine node582 (move 4 node55)
private theorem node584 : Cert [(0,1), (0,1), (0,1), (0,5), (4,5), (4,6)] 8 :=
  ask [(0,1), (0,1), (0,1), (0,5), (4,5), (4,6)] 3 2 node581 node583
private theorem node585 : Cert [(0,2), (0,2), (0,2), (0,5), (4,5), (4,6)] 9 :=
  ask [(0,2), (0,2), (0,2), (0,5), (4,5), (4,6)] 2 1 node579 node584
private theorem node586 : Cert [(0,1), (1,1), (1,1), (1,3)] 3 :=
  combine node1 (move 1 node317)
private theorem node587 : Cert [(0,1), (0,1), (0,1), (0,3)] 4 :=
  ask [(0,1), (0,1), (0,1), (0,3)] 1 0 node586 node321
private theorem node588 : Cert [(0,2), (0,2), (0,2), (0,3)] 5 :=
  ask [(0,2), (0,2), (0,2), (0,3)] 2 1 node264 node587
private theorem node589 : Cert [(0,2), (0,2), (0,2), (0,3), (3,3), (3,6)] 7 :=
  combine node588 (move 3 node21)
private theorem node590 : Cert [(0,0), (0,0), (0,0), (0,4)] 3 :=
  combine (point 1) node449
private theorem node591 : Cert [(0,1), (0,1), (1,1), (1,1), (1,1), (1,5)] 5 :=
  combine node6 (move 1 node590)
private theorem node592 : Cert [(0,0), (0,1), (0,1), (0,5)] 5 :=
  combine (point 1) node384
private theorem node593 : Cert [(0,0), (0,0), (0,1), (0,1), (0,5)] 5 :=
  combine (point 1) node592
private theorem node594 : Cert [(0,0), (0,0), (0,0), (0,1), (0,1), (0,5)] 5 :=
  combine (point 1) node593
private theorem node595 : Cert [(0,1), (0,1), (0,1), (0,1), (0,1), (0,5)] 6 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,1), (0,5)] 2 0 node591 node594
private theorem node596 : Cert [(0,1), (0,1), (1,1), (1,1), (1,5)] 5 :=
  combine node6 (move 1 node449)
private theorem node597 : Cert [(0,0), (0,0), (0,0), (0,1), (0,5)] 4 :=
  combine (point 1) node452
private theorem node598 : Cert [(0,1), (0,1), (0,1), (0,1), (0,5)] 6 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,5)] 2 0 node596 node597
private theorem node599 : Cert [(0,0), (1,2), (1,2), (1,2), (1,2), (1,6)] 6 :=
  combine (point 1) (move 1 node598)
private theorem node600 : Cert [(0,2), (1,2), (1,2), (1,2), (1,2), (1,6)] 7 :=
  ask [(0,2), (1,2), (1,2), (1,2), (1,2), (1,6)] 0 0 (move 1 node595) node599
private theorem node601 : Cert [(0,2), (0,2), (2,2), (2,6)] 6 :=
  combine node15 (move 2 node28)
private theorem node602 : Cert [(0,0), (0,0), (0,5)] 3 :=
  combine (point 1) node92
private theorem node603 : Cert [(0,1), (1,1), (1,1), (1,6)] 4 :=
  combine node1 (move 1 node602)
private theorem node604 : Cert [(0,0), (0,6)] 3 :=
  combine (point 1) node113
private theorem node605 : Cert [(0,1), (0,6)] 4 :=
  ask [(0,1), (0,6)] 0 0 (move 1 node92) node604
private theorem node606 : Cert [(0,0), (0,1), (0,6)] 4 :=
  combine (point 1) node605
private theorem node607 : Cert [(0,0), (0,0), (0,1), (0,6)] 4 :=
  combine (point 1) node606
private theorem node608 : Cert [(0,1), (0,1), (0,1), (0,6)] 5 :=
  ask [(0,1), (0,1), (0,1), (0,6)] 1 0 node603 node607
private theorem node609 : Cert [(0,2), (0,2), (0,2), (0,6)] 7 :=
  ask [(0,2), (0,2), (0,2), (0,6)] 2 1 node601 node608
private theorem node610 : Cert [(0,0), (0,2), (0,2), (0,2), (0,6)] 7 :=
  combine (point 1) node609
private theorem node611 : Cert [(0,0), (0,0), (0,2), (0,2), (0,2), (0,6)] 7 :=
  combine (point 1) node610
private theorem node612 : Cert [(0,2), (0,2), (0,2), (0,2), (0,2), (0,6)] 8 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,2), (0,6)] 1 0 node600 node611
private theorem node613 : Cert [(0,2), (0,2), (0,2), (0,3), (0,3), (0,6)] 9 :=
  ask [(0,2), (0,2), (0,2), (0,3), (0,3), (0,6)] 4 2 node589 node612
private theorem node614 : Cert [(0,2), (0,2), (0,2), (0,5), (0,5), (0,6)] 10 :=
  ask [(0,2), (0,2), (0,2), (0,5), (0,5), (0,6)] 4 3 node585 node613
private theorem node615 : Cert [(0,1), (0,1), (0,4), (4,4), (4,5)] 5 :=
  combine node485 (move 4 node5)
private theorem node616 : Cert [(0,1), (0,1), (0,3), (3,3), (3,5)] 6 :=
  combine node379 (move 3 node14)
private theorem node617 : Cert [(0,1), (0,1), (0,4), (3,4), (3,5)] 7 :=
  ask [(0,1), (0,1), (0,4), (3,4), (3,5)] 3 3 node615 node616
private theorem node618 : Cert [(0,2), (3,5), (4,5), (4,6)] 6 :=
  combine node13 (move 3 node580)
private theorem node619 : Cert [(0,2), (0,2), (4,5), (4,6)] 6 :=
  combine node15 (move 4 node55)
private theorem node620 : Cert [(0,2), (0,5), (4,5), (4,6)] 7 :=
  ask [(0,2), (0,5), (4,5), (4,6)] 1 2 node618 node619
private theorem node621 : Cert [(0,0), (0,2), (0,5), (4,5), (4,6)] 7 :=
  combine (point 1) node620
private theorem node622 : Cert [(0,2), (0,2), (0,5), (4,5), (4,6)] 8 :=
  ask [(0,2), (0,2), (0,5), (4,5), (4,6)] 0 0 (move 1 node617) node621
private theorem node623 : Cert [(0,2), (0,2), (2,3), (2,3), (2,6)] 7 :=
  combine node15 (move 2 node485)
private theorem node624 : Cert [(0,1), (0,1), (0,1), (2,3), (2,6)] 6 :=
  combine node12 (move 2 node410)
private theorem node625 : Cert [(0,1), (0,1), (0,1), (0,1), (4,6)] 5 :=
  combine node9 (move 4 node13)
private theorem node626 : Cert [(0,1), (0,1), (1,1), (1,1), (1,3)] 4 :=
  combine node6 (move 1 node317)
private theorem node627 : Cert [(0,0), (0,0), (0,0), (0,1), (0,3)] 3 :=
  combine (point 1) node321
private theorem node628 : Cert [(0,1), (0,1), (0,1), (0,1), (0,3)] 5 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,3)] 2 0 node626 node627
private theorem node629 : Cert [(0,1), (0,1), (0,1), (0,1), (0,6)] 6 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,6)] 4 3 node625 node628
private theorem node630 : Cert [(0,1), (0,1), (0,1), (0,3), (0,6)] 7 :=
  ask [(0,1), (0,1), (0,1), (0,3), (0,6)] 3 1 node624 node629
private theorem node631 : Cert [(0,2), (0,2), (0,3), (0,3), (0,6)] 8 :=
  ask [(0,2), (0,2), (0,3), (0,3), (0,6)] 2 1 node623 node630
private theorem node632 : Cert [(0,2), (0,2), (0,5), (0,5), (0,6)] 9 :=
  ask [(0,2), (0,2), (0,5), (0,5), (0,6)] 3 3 node622 node631
private theorem node633 : Cert [(0,3), (0,6), (0,6), (6,7)] 8 :=
  combine node569 (move 6 node1)
private theorem node634 : Cert [(0,1), (0,3), (0,3), (0,3)] 6 :=
  ask [(0,1), (0,3), (0,3), (0,3)] 0 0 (move 1 node18) node25
private theorem node635 : Cert [(0,2), (0,4), (0,4), (0,4)] 7 :=
  ask [(0,2), (0,4), (0,4), (0,4)] 0 0 (move 1 node634) node32
private theorem node636 : Cert [(0,0), (0,5), (0,5)] 5 :=
  combine (point 1) node94
private theorem node637 : Cert [(0,5), (0,5), (0,5)] 7 :=
  ask [(0,5), (0,5), (0,5)] 0 0 (move 1 node31) node636
private theorem node638 : Cert [(0,0), (0,5), (0,5), (0,5)] 7 :=
  combine (point 1) node637
private theorem node639 : Cert [(0,3), (0,5), (0,5), (0,5)] 8 :=
  ask [(0,3), (0,5), (0,5), (0,5)] 0 0 (move 1 node635) node638
private theorem node640 : Cert [(0,3), (0,6), (0,6), (0,7)] 9 :=
  ask [(0,3), (0,6), (0,6), (0,7)] 3 5 node633 node639
private theorem node641 : Cert [(0,0), (0,3), (0,6), (0,6), (0,7)] 9 :=
  combine (point 1) node640
private theorem node642 : Cert [(0,3), (0,3), (0,6), (0,6), (0,7)] 10 :=
  ask [(0,3), (0,3), (0,6), (0,6), (0,7)] 0 0 (move 1 node632) node641
private theorem node643 : Cert [(0,0), (0,3), (0,3), (0,6), (0,6), (0,7)] 10 :=
  combine (point 1) node642
private theorem node644 : Cert [(0,3), (0,3), (0,3), (0,6), (0,6), (0,7)] 11 :=
  ask [(0,3), (0,3), (0,3), (0,6), (0,6), (0,7)] 0 0 (move 1 node614) node643
private theorem node645 : Cert [(0,3), (0,3), (0,3), (0,6), (0,6), (0,7), (10,11)] 12 :=
  combine node644 (move 10 node1)
private theorem node646 : Cert [(0,3), (0,3), (0,3), (0,6), (0,6), (0,11), (10,11)] 13 :=
  ask [(0,3), (0,3), (0,3), (0,6), (0,6), (0,11), (10,11)] 5 7 node574 node645
private theorem node647 : Cert [(0,3), (0,3), (0,3), (0,11), (0,11), (0,11), (10,11)] 14 :=
  ask [(0,3), (0,3), (0,3), (0,11), (0,11), (0,11), (10,11)] 4 6 node564 node646
private theorem node648 : Cert [(0,4), (3,4), (7,12), (8,12), (8,12), (11,12)] 11 :=
  combine node195 (move 7 node541)
private theorem node649 : Cert [(0,4), (4,4), (4,6)] 5 :=
  combine node61 (move 4 node13)
private theorem node650 : Cert [(0,4), (3,4), (3,6)] 6 :=
  ask [(0,4), (3,4), (3,6)] 1 3 node649 node79
private theorem node651 : Cert [(0,4), (3,4), (3,6), (8,12), (8,12), (11,12)] 11 :=
  combine node650 (move 8 node182)
private theorem node652 : Cert [(0,4), (3,4), (3,12), (8,12), (8,12), (11,12)] 12 :=
  ask [(0,4), (3,4), (3,12), (8,12), (8,12), (11,12)] 2 6 node648 node651
private theorem node653 : Cert [(0,4), (3,4), (5,7), (5,7)] 7 :=
  combine node195 (move 5 node15)
private theorem node654 : Cert [(0,2), (1,2), (1,2), (4,5)] 4 :=
  combine node75 (move 4 node1)
private theorem node655 : Cert [(0,0), (1,2), (1,2), (1,3)] 3 :=
  combine (point 1) (move 1 node383)
private theorem node656 : Cert [(0,2), (1,2), (1,2), (1,3)] 5 :=
  ask [(0,2), (1,2), (1,2), (1,3)] 0 0 (move 1 node582) node655
private theorem node657 : Cert [(0,2), (1,2), (1,2), (1,5)] 6 :=
  ask [(0,2), (1,2), (1,2), (1,5)] 3 3 node654 node656
private theorem node658 : Cert [(0,1), (3,4), (3,4), (3,7)] 5 :=
  combine node1 (move 3 node485)
private theorem node659 : Cert [(0,4), (3,4), (3,4), (3,7)] 7 :=
  ask [(0,4), (3,4), (3,4), (3,7)] 0 1 (move 2 node657) node658
private theorem node660 : Cert [(0,4), (3,4), (3,7), (3,7)] 8 :=
  ask [(0,4), (3,4), (3,7), (3,7)] 2 4 node653 node659
private theorem node661 : Cert [(0,4), (3,4), (3,7), (3,7), (9,12), (11,12)] 11 :=
  combine node660 (move 9 node50)
private theorem node662 : Cert [(0,4), (4,4), (4,7), (6,7), (6,8)] 8 :=
  combine node61 (move 4 node577)
private theorem node663 : Cert [(0,4), (4,4), (4,5)] 4 :=
  combine node61 (move 4 node1)
private theorem node664 : Cert [(0,3), (3,3), (3,5)] 4 :=
  combine node20 (move 3 node14)
private theorem node665 : Cert [(0,4), (3,4), (3,5)] 5 :=
  ask [(0,4), (3,4), (3,5)] 1 3 node663 node664
private theorem node666 : Cert [(0,3), (3,3), (3,7), (6,7), (6,8)] 7 :=
  combine node42 (move 3 node665)
private theorem node667 : Cert [(0,4), (3,4), (3,7), (6,7), (6,8)] 9 :=
  ask [(0,4), (3,4), (3,7), (6,7), (6,8)] 1 3 node662 node666
private theorem node668 : Cert [(0,4), (3,4), (3,5), (5,5), (5,8)] 7 :=
  combine node665 (move 5 node21)
private theorem node669 : Cert [(0,4), (3,4), (4,4), (4,4), (4,8)] 7 :=
  combine node195 (move 4 node449)
private theorem node670 : Cert [(0,3), (3,3), (3,3), (3,4), (3,8)] 6 :=
  combine node20 (move 3 node452)
private theorem node671 : Cert [(0,4), (3,4), (3,4), (3,4), (3,8)] 8 :=
  ask [(0,4), (3,4), (3,4), (3,4), (3,8)] 2 3 node669 node670
private theorem node672 : Cert [(0,4), (3,4), (3,5), (3,5), (3,8)] 9 :=
  ask [(0,4), (3,4), (3,5), (3,5), (3,8)] 3 4 node668 node671
private theorem node673 : Cert [(0,4), (3,4), (3,7), (3,7), (3,8)] 10 :=
  ask [(0,4), (3,4), (3,7), (3,7), (3,8)] 3 5 node667 node672
private theorem node674 : Cert [(0,4), (3,4), (3,7), (3,7), (3,8), (11,12)] 11 :=
  combine node673 (move 11 node1)
private theorem node675 : Cert [(0,4), (3,4), (3,7), (3,7), (3,12), (11,12)] 12 :=
  ask [(0,4), (3,4), (3,7), (3,7), (3,12), (11,12)] 4 8 node661 node674
private theorem node676 : Cert [(0,4), (3,4), (3,12), (3,12), (3,12), (11,12)] 13 :=
  ask [(0,4), (3,4), (3,12), (3,12), (3,12), (11,12)] 3 7 node652 node675
private theorem node677 : Cert [(0,5), (3,5)] 5 :=
  ask [(0,5), (3,5)] 1 4 node115 node195
private theorem node678 : Cert [(0,5), (3,5), (5,5)] 5 :=
  combine node677 (move 5 (point 1))
private theorem node679 : Cert [(0,5), (3,5), (5,5), (5,5)] 5 :=
  combine node678 (move 5 (point 1))
private theorem node680 : Cert [(0,4), (3,4), (4,4)] 4 :=
  combine node195 (move 4 (point 1))
private theorem node681 : Cert [(0,4), (3,4), (4,4), (4,5)] 5 :=
  combine node680 (move 4 node1)
private theorem node682 : Cert [(0,5), (3,5), (4,5), (4,5)] 6 :=
  ask [(0,5), (3,5), (4,5), (4,5)] 2 4 node679 node681
private theorem node683 : Cert [(0,1), (0,1), (6,11), (9,11), (10,11), (10,11)] 8 :=
  combine node6 (move 6 node682)
private theorem node684 : Cert [(0,1), (0,1), (0,5), (9,11), (10,11), (10,11)] 8 :=
  combine node384 (move 9 node75)
private theorem node685 : Cert [(0,1), (0,1), (0,11), (9,11), (10,11), (10,11)] 9 :=
  ask [(0,1), (0,1), (0,11), (9,11), (10,11), (10,11)] 2 5 node683 node684
private theorem node686 : Cert [(0,3), (1,3), (3,3)] 4 :=
  combine node70 (move 3 (point 1))
private theorem node687 : Cert [(0,3), (1,3), (3,3), (3,3)] 4 :=
  combine node686 (move 3 (point 1))
private theorem node688 : Cert [(0,2), (1,2), (2,2), (2,3)] 4 :=
  combine node152 (move 2 node1)
private theorem node689 : Cert [(0,3), (1,3), (2,3), (2,3)] 5 :=
  ask [(0,3), (1,3), (2,3), (2,3)] 2 2 node687 node688
private theorem node690 : Cert [(0,2), (4,6), (5,6), (5,6)] 5 :=
  combine node13 (move 4 node75)
private theorem node691 : Cert [(0,6), (4,6), (5,6), (5,6)] 6 :=
  ask [(0,6), (4,6), (5,6), (5,6)] 0 2 (move 3 node689) node690
private theorem node692 : Cert [(0,2), (6,12), (10,12), (11,12), (11,12)] 8 :=
  combine node13 (move 6 node691)
private theorem node693 : Cert [(0,2), (0,5), (10,12), (11,12), (11,12)] 8 :=
  combine node416 (move 10 node75)
private theorem node694 : Cert [(0,2), (0,12), (10,12), (11,12), (11,12)] 9 :=
  ask [(0,2), (0,12), (10,12), (11,12), (11,12)] 1 5 node692 node693
private theorem node695 : Cert [(0,0), (0,2), (0,12), (10,12), (11,12), (11,12)] 9 :=
  combine (point 1) node694
private theorem node696 : Cert [(0,2), (0,2), (0,12), (10,12), (11,12), (11,12)] 10 :=
  ask [(0,2), (0,2), (0,12), (10,12), (11,12), (11,12)] 0 0 (move 1 node685) node695
private theorem node697 : Cert [(0,1), (0,1), (4,8), (6,8)] 6 :=
  combine node6 (move 4 node40)
private theorem node698 : Cert [(0,1), (0,1), (0,3), (6,8)] 6 :=
  combine node379 (move 6 node13)
private theorem node699 : Cert [(0,1), (0,1), (0,8), (6,8)] 7 :=
  ask [(0,1), (0,1), (0,8), (6,8)] 2 3 node697 node698
private theorem node700 : Cert [(0,2), (5,9), (7,9)] 6 :=
  combine node13 (move 5 node40)
private theorem node701 : Cert [(0,2), (0,4), (7,9)] 6 :=
  combine node175 (move 7 node13)
private theorem node702 : Cert [(0,2), (0,9), (7,9)] 7 :=
  ask [(0,2), (0,9), (7,9)] 1 4 node700 node701
private theorem node703 : Cert [(0,0), (0,2), (0,9), (7,9)] 7 :=
  combine (point 1) node702
private theorem node704 : Cert [(0,2), (0,2), (0,9), (7,9)] 8 :=
  ask [(0,2), (0,2), (0,9), (7,9)] 0 0 (move 1 node699) node703
private theorem node705 : Cert [(0,2), (0,2), (0,9), (7,9), (11,12), (11,12)] 10 :=
  combine node704 (move 11 node6)
private theorem node706 : Cert [(0,2), (0,2), (0,12), (7,12), (11,12), (11,12)] 11 :=
  ask [(0,2), (0,2), (0,12), (7,12), (11,12), (11,12)] 3 9 node696 node705
private theorem node707 : Cert [(0,5), (2,5), (2,5)] 6 :=
  ask [(0,5), (2,5), (2,5)] 0 1 (move 2 node24) node464
private theorem node708 : Cert [(0,1), (0,1), (4,9), (6,9), (6,9)] 8 :=
  combine node6 (move 4 node707)
private theorem node709 : Cert [(0,1), (0,1), (0,3), (6,9), (6,9)] 8 :=
  combine node379 (move 6 node22)
private theorem node710 : Cert [(0,1), (0,1), (0,9), (6,9), (6,9)] 9 :=
  ask [(0,1), (0,1), (0,9), (6,9), (6,9)] 2 3 node708 node709
private theorem node711 : Cert [(0,2), (5,10), (7,10), (7,10)] 8 :=
  combine node13 (move 5 node707)
private theorem node712 : Cert [(0,2), (0,4), (7,10), (7,10)] 8 :=
  combine node175 (move 7 node22)
private theorem node713 : Cert [(0,2), (0,10), (7,10), (7,10)] 9 :=
  ask [(0,2), (0,10), (7,10), (7,10)] 1 4 node711 node712
private theorem node714 : Cert [(0,0), (0,2), (0,10), (7,10), (7,10)] 9 :=
  combine (point 1) node713
private theorem node715 : Cert [(0,2), (0,2), (0,10), (7,10), (7,10)] 10 :=
  ask [(0,2), (0,2), (0,10), (7,10), (7,10)] 0 0 (move 1 node710) node714
private theorem node716 : Cert [(0,2), (0,2), (0,10), (7,10), (7,10), (11,12)] 11 :=
  combine node715 (move 11 node1)
private theorem node717 : Cert [(0,2), (0,2), (0,12), (7,12), (7,12), (11,12)] 12 :=
  ask [(0,2), (0,2), (0,12), (7,12), (7,12), (11,12)] 4 10 node706 node716
private theorem node718 : Cert [(0,3), (0,3), (6,9)] 6 :=
  combine node22 (move 6 node20)
private theorem node719 : Cert [(0,3), (0,3), (0,9)] 7 :=
  ask [(0,3), (0,3), (0,9)] 2 5 node718 node550
private theorem node720 : Cert [(0,3), (0,3), (0,9), (9,9)] 7 :=
  combine node719 (move 9 (point 1))
private theorem node721 : Cert [(0,0), (0,2), (0,7)] 5 :=
  combine (point 1) node389
private theorem node722 : Cert [(0,2), (0,2), (0,7)] 6 :=
  ask [(0,2), (0,2), (0,7)] 0 0 (move 1 node380) node721
private theorem node723 : Cert [(0,3), (0,8)] 5 :=
  ask [(0,3), (0,8)] 1 4 node222 node523
private theorem node724 : Cert [(0,0), (0,3), (0,8)] 5 :=
  combine (point 1) node723
private theorem node725 : Cert [(0,3), (0,3), (0,8)] 7 :=
  ask [(0,3), (0,3), (0,8)] 0 0 (move 1 node722) node724
private theorem node726 : Cert [(0,3), (0,3), (0,8), (8,8)] 7 :=
  combine node725 (move 8 (point 1))
private theorem node727 : Cert [(0,3), (0,3), (0,9), (8,9)] 8 :=
  ask [(0,3), (0,3), (0,9), (8,9)] 3 8 node720 node726
private theorem node728 : Cert [(0,2), (0,2), (3,6), (3,6), (3,12), (11,12)] 11 :=
  combine node15 (move 3 node727)
private theorem node729 : Cert [(0,2), (0,2), (2,2)] 3 :=
  combine node15 (move 2 (point 1))
private theorem node730 : Cert [(0,9)] 4 :=
  ask [(0,9)] 0 4 (move 5 node27) node27
private theorem node731 : Cert [(0,0), (0,9)] 4 :=
  combine (point 1) node730
private theorem node732 : Cert [(0,10)] 4 :=
  ask [(0,10)] 0 4 (move 5 node91) node27
private theorem node733 : Cert [(0,0), (0,10)] 4 :=
  combine (point 1) node732
private theorem node734 : Cert [(0,1), (0,10)] 5 :=
  ask [(0,1), (0,10)] 0 0 (move 1 node731) node733
private theorem node735 : Cert [(0,4), (0,10)] 6 :=
  ask [(0,4), (0,10)] 0 1 (move 2 node213) node734
private theorem node736 : Cert [(0,4), (0,10), (10,10)] 6 :=
  combine node735 (move 10 (point 1))
private theorem node737 : Cert [(0,4), (6,9)] 5 :=
  combine node27 (move 6 node20)
private theorem node738 : Cert [(0,4), (4,5)] 4 :=
  combine node27 (move 4 node1)
private theorem node739 : Cert [(0,4), (0,5)] 5 :=
  ask [(0,4), (0,5)] 1 3 node738 node22
private theorem node740 : Cert [(0,4), (0,9)] 6 :=
  ask [(0,4), (0,9)] 1 5 node737 node739
private theorem node741 : Cert [(0,4), (0,9), (9,9)] 6 :=
  combine node740 (move 9 (point 1))
private theorem node742 : Cert [(0,4), (0,10), (9,10)] 7 :=
  ask [(0,4), (0,10), (9,10)] 2 9 node736 node741
private theorem node743 : Cert [(0,2), (0,2), (2,2), (2,6), (2,12), (11,12)] 10 :=
  combine node729 (move 2 node742)
private theorem node744 : Cert [(0,1), (0,1), (0,1), (0,6), (8,12), (11,12)] 9 :=
  combine node608 (move 8 node195)
private theorem node745 : Cert [(0,1), (0,1), (0,1), (3,6), (3,7)] 6 :=
  combine node12 (move 3 node523)
private theorem node746 : Cert [(0,1), (0,1), (0,1), (0,2), (5,7)] 6 :=
  combine node582 (move 5 node13)
private theorem node747 : Cert [(0,1), (0,1), (0,1), (0,2), (3,4)] 5 :=
  combine node582 (move 3 node1)
private theorem node748 : Cert [(0,1), (0,1), (0,1), (0,2), (0,4)] 6 :=
  ask [(0,1), (0,1), (0,1), (0,2), (0,4)] 4 2 node747 node335
private theorem node749 : Cert [(0,1), (0,1), (0,1), (0,2), (0,7)] 7 :=
  ask [(0,1), (0,1), (0,1), (0,2), (0,7)] 4 4 node746 node748
private theorem node750 : Cert [(0,1), (0,1), (0,1), (0,6), (0,7)] 8 :=
  ask [(0,1), (0,1), (0,1), (0,6), (0,7)] 3 2 node745 node749
private theorem node751 : Cert [(0,1), (0,1), (0,1), (0,6), (0,7), (11,12)] 9 :=
  combine node750 (move 11 node1)
private theorem node752 : Cert [(0,1), (0,1), (0,1), (0,6), (0,12), (11,12)] 10 :=
  ask [(0,1), (0,1), (0,1), (0,6), (0,12), (11,12)] 4 7 node744 node751
private theorem node753 : Cert [(0,2), (0,2), (0,2), (0,6), (0,12), (11,12)] 11 :=
  ask [(0,2), (0,2), (0,2), (0,6), (0,12), (11,12)] 2 1 node743 node752
private theorem node754 : Cert [(0,2), (0,2), (0,6), (0,6), (0,12), (11,12)] 12 :=
  ask [(0,2), (0,2), (0,6), (0,6), (0,12), (11,12)] 2 2 node728 node753
private theorem node755 : Cert [(0,2), (0,2), (0,12), (0,12), (0,12), (11,12)] 13 :=
  ask [(0,2), (0,2), (0,12), (0,12), (0,12), (11,12)] 3 6 node717 node754
private theorem node756 : Cert [(0,4), (0,4), (0,12), (0,12), (0,12), (11,12)] 14 :=
  ask [(0,4), (0,4), (0,12), (0,12), (0,12), (11,12)] 1 2 node676 node755
private theorem node757 : Cert [(0,0), (0,4), (0,4), (0,12), (0,12), (0,12), (11,12)] 14 :=
  combine (point 1) node756
private theorem node758 : Cert [(0,4), (0,4), (0,4), (0,12), (0,12), (0,12), (11,12)] 15 :=
  ask [(0,4), (0,4), (0,4), (0,12), (0,12), (0,12), (11,12)] 0 0 (move 1 node647) node757
private theorem node759 : Cert [(0,3), (0,3), (4,6), (4,6)] 7 :=
  combine node22 (move 4 node15)
private theorem node760 : Cert [(0,6), (0,6), (4,6), (4,6)] 8 :=
  ask [(0,6), (0,6), (4,6), (4,6)] 1 3 node123 node759
private theorem node761 : Cert [(0,0), (0,6), (0,6), (4,6), (4,6)] 8 :=
  combine (point 1) node760
private theorem node762 : Cert [(0,2), (0,2), (2,2), (2,8), (2,8), (6,8), (6,8)] 11 :=
  combine node15 (move 2 node761)
private theorem node763 : Cert [(0,1), (0,1), (0,1), (3,8), (3,8), (6,8), (6,8)] 9 :=
  combine node12 (move 3 node371)
private theorem node764 : Cert [(0,1), (0,1), (0,1), (0,2), (5,8), (6,8)] 8 :=
  combine node582 (move 5 node70)
private theorem node765 : Cert [(0,1), (0,1), (0,1), (0,2), (0,4), (6,8)] 8 :=
  combine node748 (move 6 node13)
private theorem node766 : Cert [(0,1), (0,1), (0,1), (0,2), (0,8), (6,8)] 9 :=
  ask [(0,1), (0,1), (0,1), (0,2), (0,8), (6,8)] 4 4 node764 node765
private theorem node767 : Cert [(0,1), (0,1), (0,1), (0,2), (0,8), (6,8), (8,8)] 9 :=
  combine node766 (move 8 (point 1))
private theorem node768 : Cert [(0,1), (0,1), (0,1), (0,2), (4,7), (6,7), (6,7)] 8 :=
  combine node582 (move 4 node45)
private theorem node769 : Cert [(0,0), (0,1), (0,2), (0,3)] 5 :=
  combine (point 1) node427
private theorem node770 : Cert [(0,0), (0,0), (0,1), (0,2), (0,3)] 5 :=
  combine (point 1) node769
private theorem node771 : Cert [(0,1), (0,1), (0,1), (0,2), (0,3)] 6 :=
  ask [(0,1), (0,1), (0,1), (0,2), (0,3)] 1 0 node401 node770
private theorem node772 : Cert [(0,1), (0,1), (0,1), (0,2), (0,3), (6,7), (6,7)] 8 :=
  combine node771 (move 6 node6)
private theorem node773 : Cert [(0,1), (0,1), (0,1), (0,2), (0,7), (6,7), (6,7)] 9 :=
  ask [(0,1), (0,1), (0,1), (0,2), (0,7), (6,7), (6,7)] 4 3 node768 node772
private theorem node774 : Cert [(0,1), (0,1), (0,1), (0,2), (0,8), (6,8), (6,8)] 10 :=
  ask [(0,1), (0,1), (0,1), (0,2), (0,8), (6,8), (6,8)] 6 7 node767 node773
private theorem node775 : Cert [(0,1), (0,1), (0,1), (0,8), (0,8), (6,8), (6,8)] 11 :=
  ask [(0,1), (0,1), (0,1), (0,8), (0,8), (6,8), (6,8)] 3 2 node763 node774
private theorem node776 : Cert [(0,2), (0,2), (0,2), (0,8), (0,8), (6,8), (6,8)] 12 :=
  ask [(0,2), (0,2), (0,2), (0,8), (0,8), (6,8), (6,8)] 2 1 node762 node775
private theorem node777 : Cert [(0,3), (0,3), (0,3), (0,6)] 8 :=
  ask [(0,3), (0,3), (0,3), (0,6)] 0 0 (move 1 node454) node493
private theorem node778 : Cert [(0,0), (0,3), (0,3), (0,3), (0,6)] 8 :=
  combine (point 1) node777
private theorem node779 : Cert [(0,2), (0,2), (2,2), (2,5), (2,5), (2,5), (2,8)] 11 :=
  combine node15 (move 2 node778)
private theorem node780 : Cert [(0,0), (0,4), (2,4)] 4 :=
  combine (point 1) node40
private theorem node781 : Cert [(0,0), (0,0), (0,4), (2,4)] 4 :=
  combine (point 1) node780
private theorem node782 : Cert [(0,1), (1,1), (1,1), (1,5), (3,5)] 5 :=
  combine node1 (move 1 node781)
private theorem node783 : Cert [(0,0), (0,5), (3,5)] 5 :=
  combine (point 1) node677
private theorem node784 : Cert [(0,1), (0,5), (3,5)] 6 :=
  ask [(0,1), (0,5), (3,5)] 0 0 (move 1 node780) node783
private theorem node785 : Cert [(0,0), (0,1), (0,5), (3,5)] 6 :=
  combine (point 1) node784
private theorem node786 : Cert [(0,0), (0,0), (0,1), (0,5), (3,5)] 6 :=
  combine (point 1) node785
private theorem node787 : Cert [(0,1), (0,1), (0,1), (0,5), (3,5)] 7 :=
  ask [(0,1), (0,1), (0,1), (0,5), (3,5)] 1 0 node782 node786
private theorem node788 : Cert [(0,1), (0,1), (0,1), (0,5), (3,5), (5,5), (5,8)] 9 :=
  combine node787 (move 5 node21)
private theorem node789 : Cert [(0,3), (2,3), (2,3), (5,7)] 6 :=
  combine node45 (move 5 node13)
private theorem node790 : Cert [(0,3), (2,3), (2,3), (2,7)] 7 :=
  ask [(0,3), (2,3), (2,3), (2,7)] 3 4 node789 node476
private theorem node791 : Cert [(0,0), (0,3), (2,3), (2,3), (2,7)] 7 :=
  combine (point 1) node790
private theorem node792 : Cert [(0,0), (0,0), (0,3), (2,3), (2,3), (2,7)] 7 :=
  combine (point 1) node791
private theorem node793 : Cert [(0,1), (1,1), (1,1), (1,4), (3,4), (3,4), (3,8)] 8 :=
  combine node1 (move 1 node792)
private theorem node794 : Cert [(0,0), (1,2), (1,2), (1,6)] 5 :=
  combine (point 1) (move 1 node384)
private theorem node795 : Cert [(0,2), (1,2), (1,2), (1,6)] 6 :=
  ask [(0,2), (1,2), (1,2), (1,6)] 0 0 (move 1 node453) node794
private theorem node796 : Cert [(0,1), (3,4), (3,4), (3,8)] 6 :=
  combine node1 (move 3 node384)
private theorem node797 : Cert [(0,4), (3,4), (3,4), (3,8)] 7 :=
  ask [(0,4), (3,4), (3,4), (3,8)] 0 1 (move 2 node795) node796
private theorem node798 : Cert [(0,0), (0,4), (3,4), (3,4), (3,8)] 7 :=
  combine (point 1) node797
private theorem node799 : Cert [(0,1), (0,4), (3,4), (3,4), (3,8)] 8 :=
  ask [(0,1), (0,4), (3,4), (3,4), (3,8)] 0 0 (move 1 node791) node798
private theorem node800 : Cert [(0,0), (0,1), (0,4), (3,4), (3,4), (3,8)] 8 :=
  combine (point 1) node799
private theorem node801 : Cert [(0,0), (0,0), (0,1), (0,4), (3,4), (3,4), (3,8)] 8 :=
  combine (point 1) node800
private theorem node802 : Cert [(0,1), (0,1), (0,1), (0,4), (3,4), (3,4), (3,8)] 9 :=
  ask [(0,1), (0,1), (0,1), (0,4), (3,4), (3,4), (3,8)] 1 0 node793 node801
private theorem node803 : Cert [(0,1), (0,1), (0,1), (0,5), (3,5), (3,5), (3,8)] 10 :=
  ask [(0,1), (0,1), (0,1), (0,5), (3,5), (3,5), (3,8)] 5 4 node788 node802
private theorem node804 : Cert [(0,1), (0,1), (0,1), (0,2), (2,2), (2,5), (2,8)] 9 :=
  combine node582 (move 2 node491)
private theorem node805 : Cert [(0,1), (0,1), (0,1), (0,1), (0,1), (0,5), (6,8)] 8 :=
  combine node595 (move 6 node13)
private theorem node806 : Cert [(0,0), (0,0), (0,0), (0,4), (0,4)] 5 :=
  combine (point 1) node462
private theorem node807 : Cert [(0,1), (0,1), (1,1), (1,1), (1,1), (1,5), (1,5)] 7 :=
  combine node6 (move 1 node806)
private theorem node808 : Cert [(0,1), (0,1), (3,5), (4,5)] 5 :=
  combine node6 (move 3 node145)
private theorem node809 : Cert [(0,1), (0,1), (0,2), (4,5)] 4 :=
  combine node383 (move 4 node1)
private theorem node810 : Cert [(0,1), (0,1), (0,5), (4,5)] 6 :=
  ask [(0,1), (0,1), (0,5), (4,5)] 2 2 node808 node809
private theorem node811 : Cert [(0,0), (0,0), (0,3), (0,3)] 4 :=
  combine (point 1) node23
private theorem node812 : Cert [(0,1), (0,1), (0,3), (0,3)] 5 :=
  ask [(0,1), (0,1), (0,3), (0,3)] 1 0 node407 node811
private theorem node813 : Cert [(0,1), (0,1), (0,5), (0,5)] 7 :=
  ask [(0,1), (0,1), (0,5), (0,5)] 3 3 node810 node812
private theorem node814 : Cert [(0,0), (0,1), (0,1), (0,5), (0,5)] 7 :=
  combine (point 1) node813
private theorem node815 : Cert [(0,0), (0,0), (0,1), (0,1), (0,5), (0,5)] 7 :=
  combine (point 1) node814
private theorem node816 : Cert [(0,0), (0,0), (0,0), (0,1), (0,1), (0,5), (0,5)] 7 :=
  combine (point 1) node815
private theorem node817 : Cert [(0,1), (0,1), (0,1), (0,1), (0,1), (0,5), (0,5)] 8 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,1), (0,5), (0,5)] 2 0 node807 node816
private theorem node818 : Cert [(0,1), (0,1), (0,1), (0,1), (0,1), (0,5), (0,8)] 9 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,1), (0,5), (0,8)] 6 5 node805 node817
private theorem node819 : Cert [(0,1), (0,1), (0,1), (0,2), (0,2), (0,5), (0,8)] 10 :=
  ask [(0,1), (0,1), (0,1), (0,2), (0,2), (0,5), (0,8)] 4 1 node804 node818
private theorem node820 : Cert [(0,1), (0,1), (0,1), (0,5), (0,5), (0,5), (0,8)] 11 :=
  ask [(0,1), (0,1), (0,1), (0,5), (0,5), (0,5), (0,8)] 4 2 node803 node819
private theorem node821 : Cert [(0,2), (0,2), (0,2), (0,5), (0,5), (0,5), (0,8)] 12 :=
  ask [(0,2), (0,2), (0,2), (0,5), (0,5), (0,5), (0,8)] 2 1 node779 node820
private theorem node822 : Cert [(0,2), (0,2), (0,2), (0,8), (0,8), (0,8), (0,8)] 13 :=
  ask [(0,2), (0,2), (0,2), (0,8), (0,8), (0,8), (0,8)] 5 5 node776 node821
private theorem node823 : Cert [(0,5), (0,5), (0,5), (0,5)] 8 :=
  ask [(0,5), (0,5), (0,5), (0,5)] 0 0 (move 1 node33) node638
private theorem node824 : Cert [(0,2), (0,2), (3,8), (3,8), (3,8), (3,8)] 11 :=
  combine node15 (move 3 node823)
private theorem node825 : Cert [(0,1), (2,4), (2,4)] 4 :=
  combine node1 (move 2 node15)
private theorem node826 : Cert [(0,1), (0,4), (0,4)] 5 :=
  ask [(0,1), (0,4), (0,4)] 1 1 node825 node485
private theorem node827 : Cert [(0,1), (0,6), (0,6)] 6 :=
  ask [(0,1), (0,6), (0,6)] 2 4 node207 node826
private theorem node828 : Cert [(0,6), (0,6), (0,6)] 7 :=
  ask [(0,6), (0,6), (0,6)] 0 1 (move 2 node31) node827
private theorem node829 : Cert [(0,0), (0,6), (0,6), (0,6)] 7 :=
  combine (point 1) node828
private theorem node830 : Cert [(0,2), (0,2), (2,2), (2,8), (2,8), (2,8)] 10 :=
  combine node15 (move 2 node829)
private theorem node831 : Cert [(0,1), (2,4), (3,4)] 4 :=
  combine node1 (move 2 node145)
private theorem node832 : Cert [(0,4), (2,4), (3,4)] 5 :=
  ask [(0,4), (2,4), (3,4)] 0 1 (move 2 node147) node831
private theorem node833 : Cert [(0,2), (5,7), (6,7)] 5 :=
  combine node13 (move 5 node145)
private theorem node834 : Cert [(0,7), (5,7), (6,7)] 6 :=
  ask [(0,7), (5,7), (6,7)] 0 2 (move 3 node832) node833
private theorem node835 : Cert [(0,0), (0,7), (5,7), (6,7)] 6 :=
  combine (point 1) node834
private theorem node836 : Cert [(0,0), (0,0), (0,7), (5,7), (6,7)] 6 :=
  combine (point 1) node835
private theorem node837 : Cert [(0,1), (1,1), (1,1), (1,8), (6,8), (7,8)] 7 :=
  combine node1 (move 1 node836)
private theorem node838 : Cert [(0,1), (4,8), (6,8), (7,8)] 6 :=
  combine node1 (move 4 node832)
private theorem node839 : Cert [(0,1), (0,3), (6,8), (7,8)] 6 :=
  combine node319 (move 6 node145)
private theorem node840 : Cert [(0,1), (0,8), (6,8), (7,8)] 7 :=
  ask [(0,1), (0,8), (6,8), (7,8)] 1 3 node838 node839
private theorem node841 : Cert [(0,0), (0,1), (0,8), (6,8), (7,8)] 7 :=
  combine (point 1) node840
private theorem node842 : Cert [(0,0), (0,0), (0,1), (0,8), (6,8), (7,8)] 7 :=
  combine (point 1) node841
private theorem node843 : Cert [(0,1), (0,1), (0,1), (0,8), (6,8), (7,8)] 8 :=
  ask [(0,1), (0,1), (0,1), (0,8), (6,8), (7,8)] 1 0 node837 node842
private theorem node844 : Cert [(0,1), (0,1), (0,1), (0,5), (0,5), (7,8)] 8 :=
  combine node468 (move 7 node1)
private theorem node845 : Cert [(0,1), (0,1), (0,1), (0,8), (0,8), (7,8)] 9 :=
  ask [(0,1), (0,1), (0,1), (0,8), (0,8), (7,8)] 4 5 node843 node844
private theorem node846 : Cert [(0,0), (0,0), (0,5), (0,5), (0,5)] 7 :=
  combine (point 1) node638
private theorem node847 : Cert [(0,1), (1,1), (1,1), (1,6), (1,6), (1,6)] 8 :=
  combine node1 (move 1 node846)
private theorem node848 : Cert [(0,0), (0,1), (0,6), (0,6), (0,6)] 8 :=
  combine (point 1) node519
private theorem node849 : Cert [(0,0), (0,0), (0,1), (0,6), (0,6), (0,6)] 8 :=
  combine (point 1) node848
private theorem node850 : Cert [(0,1), (0,1), (0,1), (0,6), (0,6), (0,6)] 9 :=
  ask [(0,1), (0,1), (0,1), (0,6), (0,6), (0,6)] 1 0 node847 node849
private theorem node851 : Cert [(0,1), (0,1), (0,1), (0,8), (0,8), (0,8)] 10 :=
  ask [(0,1), (0,1), (0,1), (0,8), (0,8), (0,8)] 5 6 node845 node850
private theorem node852 : Cert [(0,2), (0,2), (0,2), (0,8), (0,8), (0,8)] 11 :=
  ask [(0,2), (0,2), (0,2), (0,8), (0,8), (0,8)] 2 1 node830 node851
private theorem node853 : Cert [(0,2), (0,2), (0,8), (0,8), (0,8), (0,8)] 12 :=
  ask [(0,2), (0,2), (0,8), (0,8), (0,8), (0,8)] 2 2 node824 node852
private theorem node854 : Cert [(0,6), (0,6), (0,6), (0,6)] 9 :=
  ask [(0,6), (0,6), (0,6), (0,6)] 0 0 (move 1 node823) node829
private theorem node855 : Cert [(0,3), (3,9), (3,9), (3,9), (3,9)] 11 :=
  combine node20 (move 3 node854)
private theorem node856 : Cert [(0,2), (0,2), (5,9), (7,9), (8,9)] 8 :=
  combine node15 (move 5 node832)
private theorem node857 : Cert [(0,0), (0,2), (0,4)] 4 :=
  combine (point 1) node175
private theorem node858 : Cert [(0,2), (0,2), (0,4)] 5 :=
  ask [(0,2), (0,2), (0,4)] 0 0 (move 1 node379) node857
private theorem node859 : Cert [(0,2), (0,2), (0,4), (7,9), (8,9)] 8 :=
  combine node858 (move 7 node145)
private theorem node860 : Cert [(0,2), (0,2), (0,9), (7,9), (8,9)] 9 :=
  ask [(0,2), (0,2), (0,9), (7,9), (8,9)] 2 4 node856 node859
private theorem node861 : Cert [(0,2), (0,2), (3,6), (3,6)] 7 :=
  combine node15 (move 3 node22)
private theorem node862 : Cert [(0,2), (0,2), (0,6), (0,6)] 8 :=
  ask [(0,2), (0,2), (0,6), (0,6)] 2 2 node861 node609
private theorem node863 : Cert [(0,2), (0,2), (0,6), (0,6), (8,9)] 9 :=
  combine node862 (move 8 node1)
private theorem node864 : Cert [(0,2), (0,2), (0,9), (0,9), (8,9)] 10 :=
  ask [(0,2), (0,2), (0,9), (0,9), (8,9)] 3 6 node860 node863
private theorem node865 : Cert [(0,2), (0,2), (3,7), (3,7), (3,7)] 9 :=
  combine node15 (move 3 node31)
private theorem node866 : Cert [(0,2), (0,2), (2,2), (2,7), (2,7)] 8 :=
  combine node15 (move 2 node636)
private theorem node867 : Cert [(0,1), (0,1), (0,1), (3,7), (3,7)] 7 :=
  combine node12 (move 3 node29)
private theorem node868 : Cert [(0,1), (0,1), (0,1), (0,7), (0,7)] 8 :=
  ask [(0,1), (0,1), (0,1), (0,7), (0,7)] 3 2 node867 node749
private theorem node869 : Cert [(0,2), (0,2), (0,2), (0,7), (0,7)] 9 :=
  ask [(0,2), (0,2), (0,2), (0,7), (0,7)] 2 1 node866 node868
private theorem node870 : Cert [(0,2), (0,2), (0,7), (0,7), (0,7)] 10 :=
  ask [(0,2), (0,2), (0,7), (0,7), (0,7)] 2 2 node865 node869
private theorem node871 : Cert [(0,2), (0,2), (0,9), (0,9), (0,9)] 11 :=
  ask [(0,2), (0,2), (0,9), (0,9), (0,9)] 4 7 node864 node870
private theorem node872 : Cert [(0,3), (0,9), (0,9), (0,9), (0,9)] 12 :=
  ask [(0,3), (0,9), (0,9), (0,9), (0,9)] 1 2 node855 node871
private theorem node873 : Cert [(0,0), (0,3), (0,9), (0,9), (0,9), (0,9)] 12 :=
  combine (point 1) node872
private theorem node874 : Cert [(0,3), (0,3), (0,9), (0,9), (0,9), (0,9)] 13 :=
  ask [(0,3), (0,3), (0,9), (0,9), (0,9), (0,9)] 0 0 (move 1 node853) node873
private theorem node875 : Cert [(0,0), (0,3), (0,3), (0,9), (0,9), (0,9), (0,9)] 13 :=
  combine (point 1) node874
private theorem node876 : Cert [(0,3), (0,3), (0,3), (0,9), (0,9), (0,9), (0,9)] 14 :=
  ask [(0,3), (0,3), (0,3), (0,9), (0,9), (0,9), (0,9)] 0 0 (move 1 node822) node875
private theorem node877 : Cert [(0,6), (2,6), (2,6), (2,6)] 8 :=
  ask [(0,6), (2,6), (2,6), (2,6)] 0 1 (move 2 node33) node513
private theorem node878 : Cert [(0,4), (4,4), (4,10), (6,10), (6,10), (6,10)] 11 :=
  combine node61 (move 4 node877)
private theorem node879 : Cert [(0,7), (3,7), (3,7), (7,7)] 7 :=
  combine node104 (move 7 (point 1))
private theorem node880 : Cert [(0,6), (3,6), (6,6)] 5 :=
  combine node140 (move 6 (point 1))
private theorem node881 : Cert [(0,5), (3,5), (3,5)] 6 :=
  ask [(0,5), (3,5), (3,5)] 2 4 node678 node180
private theorem node882 : Cert [(0,6), (3,6), (3,6)] 7 :=
  ask [(0,6), (3,6), (3,6)] 2 5 node880 node881
private theorem node883 : Cert [(0,6), (3,6), (3,6), (6,6)] 7 :=
  combine node882 (move 6 (point 1))
private theorem node884 : Cert [(0,6), (3,6), (3,6), (3,6)] 8 :=
  ask [(0,6), (3,6), (3,6), (3,6)] 3 5 node883 node172
private theorem node885 : Cert [(0,7), (3,7), (3,7), (3,7)] 9 :=
  ask [(0,7), (3,7), (3,7), (3,7)] 3 6 node879 node884
private theorem node886 : Cert [(0,3), (3,3), (3,10), (6,10), (6,10), (6,10)] 11 :=
  combine node42 (move 3 node885)
private theorem node887 : Cert [(0,4), (3,4), (3,10), (6,10), (6,10), (6,10)] 12 :=
  ask [(0,4), (3,4), (3,10), (6,10), (6,10), (6,10)] 1 3 node878 node886
private theorem node888 : Cert [(0,1), (0,1), (4,9), (5,9), (5,9), (5,9)] 10 :=
  combine node6 (move 4 node35)
private theorem node889 : Cert [(0,1), (0,1), (0,3), (5,9), (5,9), (5,9)] 10 :=
  combine node379 (move 5 node31)
private theorem node890 : Cert [(0,1), (0,1), (0,9), (5,9), (5,9), (5,9)] 11 :=
  ask [(0,1), (0,1), (0,9), (5,9), (5,9), (5,9)] 2 3 node888 node889
private theorem node891 : Cert [(0,2), (5,10), (8,10)] 7 :=
  combine node13 (move 5 node677)
private theorem node892 : Cert [(0,2), (0,4), (8,10)] 6 :=
  combine node175 (move 8 node13)
private theorem node893 : Cert [(0,2), (0,10), (8,10)] 8 :=
  ask [(0,2), (0,10), (8,10)] 1 4 node891 node892
private theorem node894 : Cert [(0,2), (0,10), (8,10), (10,10)] 8 :=
  combine node893 (move 10 (point 1))
private theorem node895 : Cert [(0,2), (5,9), (8,9), (8,9)] 6 :=
  combine node13 (move 5 node180)
private theorem node896 : Cert [(0,2), (0,4), (8,9), (8,9)] 6 :=
  combine node175 (move 8 node6)
private theorem node897 : Cert [(0,2), (0,9), (8,9), (8,9)] 7 :=
  ask [(0,2), (0,9), (8,9), (8,9)] 1 4 node895 node896
private theorem node898 : Cert [(0,2), (0,10), (8,10), (8,10)] 9 :=
  ask [(0,2), (0,10), (8,10), (8,10)] 3 9 node894 node897
private theorem node899 : Cert [(0,2), (0,7), (7,7), (7,10)] 7 :=
  combine node389 (move 7 node21)
private theorem node900 : Cert [(0,2), (0,6), (6,6), (6,10)] 8 :=
  combine node391 (move 6 node28)
private theorem node901 : Cert [(0,2), (0,7), (6,7), (6,10)] 9 :=
  ask [(0,2), (0,7), (6,7), (6,10)] 2 6 node899 node900
private theorem node902 : Cert [(0,2), (0,10), (6,10), (6,10)] 10 :=
  ask [(0,2), (0,10), (6,10), (6,10)] 2 7 node898 node901
private theorem node903 : Cert [(0,2), (0,10), (6,10), (6,10), (10,10)] 10 :=
  combine node902 (move 10 (point 1))
private theorem node904 : Cert [(0,2), (4,9), (6,9), (6,9)] 8 :=
  combine node13 (move 4 node707)
private theorem node905 : Cert [(0,2), (0,3), (6,9), (6,9)] 8 :=
  combine node388 (move 6 node22)
private theorem node906 : Cert [(0,2), (0,9), (6,9), (6,9)] 9 :=
  ask [(0,2), (0,9), (6,9), (6,9)] 1 3 node904 node905
private theorem node907 : Cert [(0,2), (0,9), (6,9), (6,9), (9,9)] 9 :=
  combine node906 (move 9 (point 1))
private theorem node908 : Cert [(0,4), (3,4), (4,4), (4,4)] 4 :=
  combine node680 (move 4 (point 1))
private theorem node909 : Cert [(0,3), (3,3), (3,3), (3,4)] 3 :=
  combine node43 (move 3 node1)
private theorem node910 : Cert [(0,4), (3,4), (3,4), (3,4)] 5 :=
  ask [(0,4), (3,4), (3,4), (3,4)] 2 3 node908 node909
private theorem node911 : Cert [(0,2), (2,2), (2,4), (2,4)] 5 :=
  combine node13 (move 2 node16)
private theorem node912 : Cert [(0,4), (2,4), (2,4), (2,4)] 6 :=
  ask [(0,4), (2,4), (2,4), (2,4)] 1 2 node910 node911
private theorem node913 : Cert [(0,2), (4,8), (6,8), (6,8), (6,8)] 8 :=
  combine node13 (move 4 node912)
private theorem node914 : Cert [(0,2), (0,3), (6,8), (6,8), (6,8)] 8 :=
  combine node388 (move 6 node17)
private theorem node915 : Cert [(0,2), (0,8), (6,8), (6,8), (6,8)] 9 :=
  ask [(0,2), (0,8), (6,8), (6,8), (6,8)] 1 3 node913 node914
private theorem node916 : Cert [(0,2), (0,9), (6,9), (6,9), (6,9)] 10 :=
  ask [(0,2), (0,9), (6,9), (6,9), (6,9)] 4 8 node907 node915
private theorem node917 : Cert [(0,2), (0,10), (6,10), (6,10), (6,10)] 11 :=
  ask [(0,2), (0,10), (6,10), (6,10), (6,10)] 4 9 node903 node916
private theorem node918 : Cert [(0,0), (0,2), (0,10), (6,10), (6,10), (6,10)] 11 :=
  combine (point 1) node917
private theorem node919 : Cert [(0,2), (0,2), (0,10), (6,10), (6,10), (6,10)] 12 :=
  ask [(0,2), (0,2), (0,10), (6,10), (6,10), (6,10)] 0 0 (move 1 node890) node918
private theorem node920 : Cert [(0,4), (0,4), (0,10), (6,10), (6,10), (6,10)] 13 :=
  ask [(0,4), (0,4), (0,10), (6,10), (6,10), (6,10)] 1 2 node887 node919
private theorem node921 : Cert [(0,2), (0,2), (0,3), (3,3), (3,8)] 8 :=
  combine node521 (move 3 node92)
private theorem node922 : Cert [(0,2), (0,2), (0,2), (0,2), (5,8)] 7 :=
  combine node19 (move 5 node20)
private theorem node923 : Cert [(0,2), (1,2), (2,2), (2,2), (2,4)] 5 :=
  combine node145 (move 2 node317)
private theorem node924 : Cert [(0,1), (1,1), (1,1), (1,2), (1,4)] 4 :=
  combine node1 (move 1 node321)
private theorem node925 : Cert [(0,2), (1,2), (1,2), (1,2), (1,4)] 6 :=
  ask [(0,2), (1,2), (1,2), (1,2), (1,4)] 2 1 node923 node924
private theorem node926 : Cert [(0,0), (0,2), (0,2), (0,4)] 5 :=
  combine (point 1) node858
private theorem node927 : Cert [(0,0), (0,0), (0,2), (0,2), (0,4)] 5 :=
  combine (point 1) node926
private theorem node928 : Cert [(0,2), (0,2), (0,2), (0,2), (0,4)] 7 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,4)] 1 0 node925 node927
private theorem node929 : Cert [(0,2), (0,2), (0,2), (0,2), (0,8)] 8 :=
  ask [(0,2), (0,2), (0,2), (0,2), (0,8)] 4 4 node922 node928
private theorem node930 : Cert [(0,2), (0,2), (0,3), (0,3), (0,8)] 9 :=
  ask [(0,2), (0,2), (0,3), (0,3), (0,8)] 3 2 node921 node929
private theorem node931 : Cert [(0,2), (0,2), (0,3), (0,3), (0,8), (8,8)] 9 :=
  combine node930 (move 8 (point 1))
private theorem node932 : Cert [(0,1), (1,1), (1,2), (1,2)] 3 :=
  combine node1 (move 1 node7)
private theorem node933 : Cert [(0,0), (0,0), (0,2), (0,2)] 3 :=
  combine (point 1) node16
private theorem node934 : Cert [(0,1), (0,1), (0,2), (0,2)] 4 :=
  ask [(0,1), (0,1), (0,2), (0,2)] 1 0 node932 node933
private theorem node935 : Cert [(0,2), (0,3), (0,3)] 5 :=
  ask [(0,2), (0,3), (0,3)] 0 0 (move 1 node326) node23
private theorem node936 : Cert [(0,0), (0,2), (0,3), (0,3)] 5 :=
  combine (point 1) node935
private theorem node937 : Cert [(0,2), (0,2), (0,3), (0,3)] 6 :=
  ask [(0,2), (0,2), (0,3), (0,3)] 0 0 (move 1 node934) node936
private theorem node938 : Cert [(0,2), (0,2), (0,3), (0,3), (5,7)] 8 :=
  combine node937 (move 5 node13)
private theorem node939 : Cert [(0,2), (0,2), (2,3), (2,3), (2,4)] 6 :=
  combine node15 (move 2 node383)
private theorem node940 : Cert [(0,1), (0,1), (0,1), (2,3), (2,4)] 5 :=
  combine node12 (move 2 node55)
private theorem node941 : Cert [(0,1), (0,1), (0,1), (0,3), (0,4)] 6 :=
  ask [(0,1), (0,1), (0,1), (0,3), (0,4)] 3 1 node940 node507
private theorem node942 : Cert [(0,2), (0,2), (0,3), (0,3), (0,4)] 7 :=
  ask [(0,2), (0,2), (0,3), (0,3), (0,4)] 2 1 node939 node941
private theorem node943 : Cert [(0,2), (0,2), (0,3), (0,3), (0,7)] 9 :=
  ask [(0,2), (0,2), (0,3), (0,3), (0,7)] 4 4 node938 node942
private theorem node944 : Cert [(0,2), (0,2), (0,3), (0,3), (0,7), (7,7)] 9 :=
  combine node943 (move 7 (point 1))
private theorem node945 : Cert [(0,2), (0,2), (0,3), (0,3), (0,8), (7,8)] 10 :=
  ask [(0,2), (0,2), (0,3), (0,3), (0,8), (7,8)] 5 7 node931 node944
private theorem node946 : Cert [(0,3), (0,4), (0,4)] 6 :=
  ask [(0,3), (0,4), (0,4)] 0 0 (move 1 node935) node30
private theorem node947 : Cert [(0,3), (0,4), (0,4), (6,9), (8,9)] 9 :=
  combine node946 (move 6 node50)
private theorem node948 : Cert [(0,1), (0,2), (2,2), (2,3)] 4 :=
  combine node55 (move 2 node5)
private theorem node949 : Cert [(0,1), (0,2), (0,2), (0,3)] 5 :=
  ask [(0,1), (0,2), (0,2), (0,3)] 2 1 node948 node587
private theorem node950 : Cert [(0,0), (0,3), (0,3), (0,4)] 6 :=
  combine (point 1) node525
private theorem node951 : Cert [(0,2), (0,3), (0,3), (0,4)] 7 :=
  ask [(0,2), (0,3), (0,3), (0,4)] 0 0 (move 1 node949) node950
private theorem node952 : Cert [(0,0), (0,4), (0,5)] 5 :=
  combine (point 1) node739
private theorem node953 : Cert [(0,4), (0,4), (0,5)] 7 :=
  ask [(0,4), (0,4), (0,5)] 0 0 (move 1 node525) node952
private theorem node954 : Cert [(0,0), (0,4), (0,4), (0,5)] 7 :=
  combine (point 1) node953
private theorem node955 : Cert [(0,3), (0,4), (0,4), (0,5)] 8 :=
  ask [(0,3), (0,4), (0,4), (0,5)] 0 0 (move 1 node951) node954
private theorem node956 : Cert [(0,3), (0,4), (0,4), (0,5), (8,9)] 9 :=
  combine node955 (move 8 node1)
private theorem node957 : Cert [(0,3), (0,4), (0,4), (0,9), (8,9)] 10 :=
  ask [(0,3), (0,4), (0,4), (0,9), (8,9)] 3 5 node947 node956
private theorem node958 : Cert [(0,0), (0,3), (0,4), (0,4), (0,9), (8,9)] 10 :=
  combine (point 1) node957
private theorem node959 : Cert [(0,3), (0,3), (0,4), (0,4), (0,9), (8,9)] 11 :=
  ask [(0,3), (0,3), (0,4), (0,4), (0,9), (8,9)] 0 0 (move 1 node945) node958
private theorem node960 : Cert [(0,2), (0,2), (2,3), (2,3), (2,6), (2,6)] 9 :=
  combine node15 (move 2 node517)
private theorem node961 : Cert [(0,1), (0,1), (0,1), (2,3), (2,6), (2,6)] 7 :=
  combine node12 (move 2 node826)
private theorem node962 : Cert [(0,1), (0,1), (0,1), (0,1), (0,6), (6,6)] 6 :=
  combine node629 (move 6 (point 1))
private theorem node963 : Cert [(0,1), (0,1), (0,1), (0,1), (0,5), (5,5)] 6 :=
  combine node598 (move 5 (point 1))
private theorem node964 : Cert [(0,1), (0,1), (0,1), (0,1), (0,6), (5,6)] 7 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,6), (5,6)] 5 5 node962 node963
private theorem node965 : Cert [(0,1), (0,1), (1,1), (1,1), (1,4), (1,4)] 6 :=
  combine node6 (move 1 node811)
private theorem node966 : Cert [(0,0), (0,1), (0,4), (0,4)] 5 :=
  combine (point 1) node826
private theorem node967 : Cert [(0,0), (0,0), (0,1), (0,4), (0,4)] 5 :=
  combine (point 1) node966
private theorem node968 : Cert [(0,0), (0,0), (0,0), (0,1), (0,4), (0,4)] 5 :=
  combine (point 1) node967
private theorem node969 : Cert [(0,1), (0,1), (0,1), (0,1), (0,4), (0,4)] 7 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,4), (0,4)] 2 0 node965 node968
private theorem node970 : Cert [(0,1), (0,1), (0,1), (0,1), (0,6), (0,6)] 8 :=
  ask [(0,1), (0,1), (0,1), (0,1), (0,6), (0,6)] 5 4 node964 node969
private theorem node971 : Cert [(0,1), (0,1), (0,1), (0,3), (0,6), (0,6)] 9 :=
  ask [(0,1), (0,1), (0,1), (0,3), (0,6), (0,6)] 3 1 node961 node970
private theorem node972 : Cert [(0,2), (0,2), (0,3), (0,3), (0,6), (0,6)] 10 :=
  ask [(0,2), (0,2), (0,3), (0,3), (0,6), (0,6)] 2 1 node960 node971
private theorem node973 : Cert [(0,1), (0,2), (0,2), (3,5), (3,5)] 7 :=
  combine node326 (move 3 node15)
private theorem node974 : Cert [(0,1), (1,2), (1,2), (1,2), (1,5)] 6 :=
  combine node1 (move 1 node516)
private theorem node975 : Cert [(0,0), (0,0), (0,2), (0,2), (0,5)] 6 :=
  combine (point 1) node487
private theorem node976 : Cert [(0,1), (0,2), (0,2), (0,2), (0,5)] 7 :=
  ask [(0,1), (0,2), (0,2), (0,2), (0,5)] 1 0 node974 node975
private theorem node977 : Cert [(0,1), (0,2), (0,2), (0,5), (0,5)] 8 :=
  ask [(0,1), (0,2), (0,2), (0,5), (0,5)] 3 2 node973 node976
private theorem node978 : Cert [(0,2), (0,3), (0,3), (0,6), (0,6)] 9 :=
  ask [(0,2), (0,3), (0,3), (0,6), (0,6)] 0 0 (move 1 node977) node572
private theorem node979 : Cert [(0,4), (4,4), (4,7), (6,7)] 6 :=
  combine node61 (move 4 node50)
private theorem node980 : Cert [(0,3), (3,3), (3,7), (6,7)] 6 :=
  combine node42 (move 3 node195)
private theorem node981 : Cert [(0,4), (3,4), (3,7), (6,7)] 7 :=
  ask [(0,4), (3,4), (3,7), (6,7)] 1 3 node979 node980
private theorem node982 : Cert [(0,4), (0,4), (0,7), (6,7)] 8 :=
  ask [(0,4), (0,4), (0,7), (6,7)] 1 2 node981 node395
private theorem node983 : Cert [(0,0), (0,3), (0,4), (0,4)] 6 :=
  combine (point 1) node946
private theorem node984 : Cert [(0,3), (0,3), (0,4), (0,4)] 7 :=
  ask [(0,3), (0,3), (0,4), (0,4)] 0 0 (move 1 node937) node983
private theorem node985 : Cert [(0,4), (0,5), (0,5)] 7 :=
  ask [(0,4), (0,5), (0,5)] 0 0 (move 1 node946) node636
private theorem node986 : Cert [(0,0), (0,4), (0,5), (0,5)] 7 :=
  combine (point 1) node985
private theorem node987 : Cert [(0,4), (0,4), (0,5), (0,5)] 8 :=
  ask [(0,4), (0,4), (0,5), (0,5)] 0 0 (move 1 node984) node986
private theorem node988 : Cert [(0,4), (0,4), (0,7), (0,7)] 9 :=
  ask [(0,4), (0,4), (0,7), (0,7)] 3 5 node982 node987
private theorem node989 : Cert [(0,0), (0,4), (0,4), (0,7), (0,7)] 9 :=
  combine (point 1) node988
private theorem node990 : Cert [(0,3), (0,4), (0,4), (0,7), (0,7)] 10 :=
  ask [(0,3), (0,4), (0,4), (0,7), (0,7)] 0 0 (move 1 node978) node989
private theorem node991 : Cert [(0,0), (0,3), (0,4), (0,4), (0,7), (0,7)] 10 :=
  combine (point 1) node990
private theorem node992 : Cert [(0,3), (0,3), (0,4), (0,4), (0,7), (0,7)] 11 :=
  ask [(0,3), (0,3), (0,4), (0,4), (0,7), (0,7)] 0 0 (move 1 node972) node991
private theorem node993 : Cert [(0,3), (0,3), (0,4), (0,4), (0,9), (0,9)] 12 :=
  ask [(0,3), (0,3), (0,4), (0,4), (0,9), (0,9)] 5 7 node959 node992
private theorem node994 : Cert [(0,4), (0,5), (5,5)] 5 :=
  combine node739 (move 5 (point 1))
private theorem node995 : Cert [(0,4), (0,5), (5,5), (5,10), (9,10)] 9 :=
  combine node994 (move 5 node165)
private theorem node996 : Cert [(0,4), (0,4), (4,4), (4,10), (9,10)] 9 :=
  combine node248 (move 4 node116)
private theorem node997 : Cert [(0,4), (0,5), (4,5), (4,10), (9,10)] 10 :=
  ask [(0,4), (0,5), (4,5), (4,10), (9,10)] 2 4 node995 node996
private theorem node998 : Cert [(0,4), (0,5), (4,5)] 6 :=
  ask [(0,4), (0,5), (4,5)] 2 4 node994 node248
private theorem node999 : Cert [(0,4), (0,5), (4,5), (6,8), (6,8)] 9 :=
  combine node998 (move 6 node15)
private theorem node1000 : Cert [(0,0), (0,1), (0,1), (0,1)] 2 :=
  combine (point 1) node12
private theorem node1001 : Cert [(0,0), (0,2), (1,2), (1,2)] 3 :=
  combine (point 1) node75
private theorem node1002 : Cert [(0,1), (0,2), (1,2), (1,2)] 4 :=
  ask [(0,1), (0,2), (1,2), (1,2)] 0 0 (move 1 node1000) node1001
private theorem node1003 : Cert [(0,0), (0,3), (2,3), (2,3)] 4 :=
  combine (point 1) node45
private theorem node1004 : Cert [(0,2), (0,3), (2,3), (2,3)] 5 :=
  ask [(0,2), (0,3), (2,3), (2,3)] 0 0 (move 1 node1002) node1003
private theorem node1005 : Cert [(0,4), (0,5), (4,5), (4,5)] 7 :=
  ask [(0,4), (0,5), (4,5), (4,5)] 0 1 (move 2 node1004) node268
private theorem node1006 : Cert [(0,4), (0,5), (4,5), (4,5), (7,8)] 8 :=
  combine node1005 (move 7 node1)
private theorem node1007 : Cert [(0,4), (0,5), (4,5), (4,5), (6,6)] 7 :=
  combine node1005 (move 6 (point 1))
private theorem node1008 : Cert [(0,4), (0,5), (4,5), (5,5)] 6 :=
  combine node998 (move 5 (point 1))
private theorem node1009 : Cert [(0,4), (0,5), (4,5), (5,5), (5,5)] 6 :=
  combine node1008 (move 5 (point 1))
private theorem node1010 : Cert [(0,4), (0,4), (4,4), (4,4), (4,5)] 6 :=
  combine node258 (move 4 node1)
private theorem node1011 : Cert [(0,4), (0,5), (4,5), (4,5), (4,5)] 7 :=
  ask [(0,4), (0,5), (4,5), (4,5), (4,5)] 3 4 node1009 node1010
private theorem node1012 : Cert [(0,4), (0,5), (4,5), (4,5), (4,6)] 8 :=
  ask [(0,4), (0,5), (4,5), (4,5), (4,6)] 4 5 node1007 node1011
private theorem node1013 : Cert [(0,4), (0,5), (4,5), (4,5), (4,8)] 9 :=
  ask [(0,4), (0,5), (4,5), (4,5), (4,8)] 4 6 node1006 node1012
private theorem node1014 : Cert [(0,4), (0,5), (4,5), (4,8), (4,8)] 10 :=
  ask [(0,4), (0,5), (4,5), (4,8), (4,8)] 3 5 node999 node1013
private theorem node1015 : Cert [(0,4), (0,5), (4,5), (4,10), (4,10)] 11 :=
  ask [(0,4), (0,5), (4,5), (4,10), (4,10)] 4 8 node997 node1014
private theorem node1016 : Cert [(0,3), (0,3), (0,3), (5,10), (5,10)] 10 :=
  combine node24 (move 5 node94)
private theorem node1017 : Cert [(0,3), (0,3), (0,3), (0,4)] 7 :=
  ask [(0,3), (0,3), (0,3), (0,4)] 0 0 (move 1 node588) node950
private theorem node1018 : Cert [(0,3), (0,3), (0,3), (0,4), (7,10)] 9 :=
  combine node1017 (move 7 node20)
private theorem node1019 : Cert [(0,3), (0,3), (0,3), (0,4), (5,6)] 8 :=
  combine node1017 (move 5 node1)
private theorem node1020 : Cert [(0,2), (0,2), (0,2), (0,3), (3,3)] 5 :=
  combine node588 (move 3 (point 1))
private theorem node1021 : Cert [(0,2), (0,2), (0,2), (0,3), (0,3)] 6 :=
  ask [(0,2), (0,2), (0,2), (0,3), (0,3)] 4 2 node1020 node361
private theorem node1022 : Cert [(0,0), (0,3), (0,3), (0,4), (0,4)] 7 :=
  combine (point 1) node984
private theorem node1023 : Cert [(0,3), (0,3), (0,3), (0,4), (0,4)] 8 :=
  ask [(0,3), (0,3), (0,3), (0,4), (0,4)] 0 0 (move 1 node1021) node1022
private theorem node1024 : Cert [(0,3), (0,3), (0,3), (0,4), (0,6)] 9 :=
  ask [(0,3), (0,3), (0,3), (0,4), (0,6)] 4 4 node1019 node1023
private theorem node1025 : Cert [(0,3), (0,3), (0,3), (0,4), (0,10)] 10 :=
  ask [(0,3), (0,3), (0,3), (0,4), (0,10)] 4 6 node1018 node1024
private theorem node1026 : Cert [(0,3), (0,3), (0,3), (0,10), (0,10)] 11 :=
  ask [(0,3), (0,3), (0,3), (0,10), (0,10)] 3 4 node1016 node1025
private theorem node1027 : Cert [(0,4), (0,5), (0,5), (0,10), (0,10)] 12 :=
  ask [(0,4), (0,5), (0,5), (0,10), (0,10)] 2 3 node1015 node1026
private theorem node1028 : Cert [(0,0), (0,4), (0,5), (0,5), (0,10), (0,10)] 12 :=
  combine (point 1) node1027
private theorem node1029 : Cert [(0,4), (0,4), (0,5), (0,5), (0,10), (0,10)] 13 :=
  ask [(0,4), (0,4), (0,5), (0,5), (0,10), (0,10)] 0 0 (move 1 node993) node1028
private theorem node1030 : Cert [(0,4), (0,4), (0,10), (0,10), (0,10), (0,10)] 14 :=
  ask [(0,4), (0,4), (0,10), (0,10), (0,10), (0,10)] 3 5 node920 node1029
private theorem node1031 : Cert [(0,0), (0,4), (0,4), (0,10), (0,10), (0,10), (0,10)] 14 :=
  combine (point 1) node1030
private theorem node1032 : Cert [(0,4), (0,4), (0,4), (0,10), (0,10), (0,10), (0,10)] 15 :=
  ask [(0,4), (0,4), (0,4), (0,10), (0,10), (0,10), (0,10)] 0 0 (move 1 node876) node1031
private theorem node1033 : Cert [(0,4), (0,4), (0,4), (0,12), (0,12), (0,12), (0,12)] 16 :=
  ask [(0,4), (0,4), (0,4), (0,12), (0,12), (0,12), (0,12)] 6 10 node758 node1032
private theorem node1034 : Cert [(0,12), (0,12), (0,12), (0,12), (0,12), (0,12), (0,12)] 17 :=
  ask [(0,12), (0,12), (0,12), (0,12), (0,12), (0,12), (0,12)] 2 4 node534 node1033

theorem upper : CanMerge 7 12 17 := solve node1034

end TapeMerge.Seven

namespace TapeMerge

public theorem canMerge_seven : CanMerge 7 12 17 := Seven.upper

/-- The savings estimate at (7,12) supplies the lower bound matching the tree. -/
public theorem seven_exact
    (extra : ∀ m n : ℕ, 1 ≤ m → m ≤ n → 36 * n ≤ 77 * m →
      m + n - 1 - M m n ≤ (8 * (19 * n - (31 * m + (if m < 16 then 5 else 11))) + 346) / 347) :
    M 7 12 = 17 :=
  le_antisymm ((M_optimum 7 12).2 _ canMerge_seven) (seven_lower extra)

end TapeMerge
