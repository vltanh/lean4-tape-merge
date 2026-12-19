module

public import TapeMerge.Band

@[expose] public section
namespace TapeMerge.Tables

set_option maxRecDepth 8000
set_option maxHeartbeats 0

/-- The affine inequalities of the induction. The fields give the two
endpoints, the total deficit, the intercept and the required length gap. -/
def b0 : Band := ⟨⟨0,0,0⟩, ⟨0,0,0⟩, 0, 11, 1⟩
def b1 : Band := ⟨⟨0,0,0⟩, ⟨0,0,0⟩, 1, 64, 1⟩
def b2 : Band := ⟨⟨0,0,0⟩, ⟨0,0,0⟩, 2, 116, 1⟩
def b3 : Band := ⟨⟨0,0,0⟩, ⟨0,0,0⟩, 3, 163, 1⟩
def b4 : Band := ⟨⟨0,0,0⟩, ⟨0,0,0⟩, 4, 207, 1⟩
def b5 : Band := ⟨⟨0,0,0⟩, ⟨0,0,0⟩, 5, 249, 1⟩
def b6 : Band := ⟨⟨0,0,0⟩, ⟨0,0,0⟩, 6, 287, 1⟩
def b7 : Band := ⟨⟨0,0,0⟩, ⟨0,0,0⟩, 7, 318, 1⟩
def b8 : Band := ⟨⟨0,0,0⟩, ⟨1,0,0⟩, 0, -2, 1⟩
def b9 : Band := ⟨⟨0,0,0⟩, ⟨1,0,0⟩, 1, 52, 1⟩
def b10 : Band := ⟨⟨0,0,0⟩, ⟨1,0,0⟩, 2, 104, 1⟩
def b11 : Band := ⟨⟨0,0,0⟩, ⟨1,0,0⟩, 3, 152, 1⟩
def b12 : Band := ⟨⟨0,0,0⟩, ⟨1,0,0⟩, 4, 197, 1⟩
def b13 : Band := ⟨⟨0,0,0⟩, ⟨1,0,0⟩, 5, 242, 1⟩
def b14 : Band := ⟨⟨0,0,0⟩, ⟨1,0,0⟩, 6, 280, 1⟩
def b15 : Band := ⟨⟨0,0,0⟩, ⟨1,0,0⟩, 7, 307, 1⟩
def b16 : Band := ⟨⟨0,0,0⟩, ⟨0,5,8⟩, 2, 64, 5⟩
def b17 : Band := ⟨⟨0,0,0⟩, ⟨0,5,8⟩, 3, 118, 5⟩
def b18 : Band := ⟨⟨0,0,0⟩, ⟨0,5,8⟩, 4, 165, 5⟩
def b19 : Band := ⟨⟨0,0,0⟩, ⟨1,5,8⟩, 2, 58, 5⟩
def b20 : Band := ⟨⟨0,0,0⟩, ⟨1,5,8⟩, 3, 111, 5⟩
def b21 : Band := ⟨⟨0,0,0⟩, ⟨1,5,8⟩, 4, 157, 5⟩
def b22 : Band := ⟨⟨0,0,0⟩, ⟨1,4,7⟩, 3, 104, 5⟩
def b23 : Band := ⟨⟨0,0,0⟩, ⟨1,4,7⟩, 4, 156, 5⟩
def b24 : Band := ⟨⟨0,0,0⟩, ⟨1,4,7⟩, 5, 203, 5⟩
def b25 : Band := ⟨⟨0,0,0⟩, ⟨0,3,5⟩, 2, 63, 4⟩
def b26 : Band := ⟨⟨0,0,0⟩, ⟨0,3,5⟩, 3, 116, 4⟩
def b27 : Band := ⟨⟨0,0,0⟩, ⟨0,3,5⟩, 4, 168, 4⟩
def b28 : Band := ⟨⟨0,0,0⟩, ⟨0,5,6⟩, 1, 26, 3⟩
def b29 : Band := ⟨⟨0,0,0⟩, ⟨0,5,6⟩, 2, 80, 3⟩
def b30 : Band := ⟨⟨0,0,0⟩, ⟨0,5,6⟩, 3, 127, 3⟩
def b31 : Band := ⟨⟨0,0,0⟩, ⟨1,4,5⟩, 2, 73, 3⟩
def b32 : Band := ⟨⟨0,0,0⟩, ⟨1,4,5⟩, 3, 125, 3⟩
def b33 : Band := ⟨⟨0,0,0⟩, ⟨1,4,5⟩, 4, 173, 3⟩
def b34 : Band := ⟨⟨0,0,0⟩, ⟨1,3,3⟩, 1, 32, 2⟩
def b35 : Band := ⟨⟨0,0,0⟩, ⟨1,3,3⟩, 2, 85, 2⟩
def b36 : Band := ⟨⟨0,0,0⟩, ⟨1,3,3⟩, 3, 132, 2⟩
def b37 : Band := ⟨⟨0,0,0⟩, ⟨0,5,4⟩, 0, -12, 1⟩
def b38 : Band := ⟨⟨0,0,0⟩, ⟨0,5,4⟩, 1, 42, 1⟩
def b39 : Band := ⟨⟨0,0,0⟩, ⟨0,5,4⟩, 2, 89, 1⟩
def b40 : Band := ⟨⟨0,0,0⟩, ⟨1,4,4⟩, 1, 20, 2⟩
def b41 : Band := ⟨⟨0,0,0⟩, ⟨1,4,4⟩, 2, 73, 2⟩
def b42 : Band := ⟨⟨0,0,0⟩, ⟨1,4,4⟩, 3, 125, 2⟩
def b43 : Band := ⟨⟨0,0,0⟩, ⟨0,4,2⟩, 0, -19, 1⟩
def b44 : Band := ⟨⟨0,0,0⟩, ⟨0,4,2⟩, 1, 35, 1⟩
def b45 : Band := ⟨⟨0,0,0⟩, ⟨0,4,2⟩, 2, 87, 1⟩
def b46 : Band := ⟨⟨0,0,0⟩, ⟨0,3,4⟩, 2, 78, 3⟩
def b47 : Band := ⟨⟨0,0,0⟩, ⟨0,3,4⟩, 3, 130, 3⟩
def b48 : Band := ⟨⟨0,0,0⟩, ⟨0,3,4⟩, 4, 177, 3⟩
def b49 : Band := ⟨⟨0,0,0⟩, ⟨0,3,1⟩, 0, -3, 1⟩
def b50 : Band := ⟨⟨0,0,0⟩, ⟨0,3,1⟩, 1, 50, 1⟩
def b51 : Band := ⟨⟨0,0,0⟩, ⟨0,3,1⟩, 2, 96, 1⟩
def b52 : Band := ⟨⟨0,0,0⟩, ⟨1,2,2⟩, 2, 78, 2⟩
def b53 : Band := ⟨⟨0,0,0⟩, ⟨1,2,2⟩, 3, 130, 2⟩
def b54 : Band := ⟨⟨0,0,0⟩, ⟨1,2,2⟩, 4, 178, 2⟩
def b55 : Band := ⟨⟨0,0,0⟩, ⟨0,5,3⟩, 0, -19, 1⟩
def b56 : Band := ⟨⟨0,0,0⟩, ⟨0,5,3⟩, 1, 35, 1⟩
def b57 : Band := ⟨⟨0,0,0⟩, ⟨0,5,3⟩, 2, 87, 1⟩
def b58 : Band := ⟨⟨1,0,0⟩, ⟨0,0,0⟩, 0, -2, 1⟩
def b59 : Band := ⟨⟨1,0,0⟩, ⟨0,0,0⟩, 1, 52, 1⟩
def b60 : Band := ⟨⟨1,0,0⟩, ⟨0,0,0⟩, 2, 104, 1⟩
def b61 : Band := ⟨⟨1,0,0⟩, ⟨0,0,0⟩, 3, 152, 1⟩
def b62 : Band := ⟨⟨1,0,0⟩, ⟨0,0,0⟩, 4, 197, 1⟩
def b63 : Band := ⟨⟨1,0,0⟩, ⟨0,0,0⟩, 5, 242, 1⟩
def b64 : Band := ⟨⟨1,0,0⟩, ⟨0,0,0⟩, 6, 280, 1⟩
def b65 : Band := ⟨⟨1,0,0⟩, ⟨0,0,0⟩, 7, 307, 1⟩
def b66 : Band := ⟨⟨1,0,0⟩, ⟨1,0,0⟩, 0, -14, 1⟩
def b67 : Band := ⟨⟨1,0,0⟩, ⟨1,0,0⟩, 1, 40, 1⟩
def b68 : Band := ⟨⟨1,0,0⟩, ⟨1,0,0⟩, 2, 92, 1⟩
def b69 : Band := ⟨⟨1,0,0⟩, ⟨1,0,0⟩, 3, 142, 1⟩
def b70 : Band := ⟨⟨1,0,0⟩, ⟨1,0,0⟩, 4, 187, 1⟩
def b71 : Band := ⟨⟨1,0,0⟩, ⟨1,0,0⟩, 5, 232, 1⟩
def b72 : Band := ⟨⟨1,0,0⟩, ⟨1,0,0⟩, 6, 276, 1⟩
def b73 : Band := ⟨⟨1,0,0⟩, ⟨1,0,0⟩, 7, 299, 1⟩
def b74 : Band := ⟨⟨1,0,0⟩, ⟨0,5,8⟩, 2, 52, 5⟩
def b75 : Band := ⟨⟨1,0,0⟩, ⟨0,5,8⟩, 3, 106, 5⟩
def b76 : Band := ⟨⟨1,0,0⟩, ⟨0,5,8⟩, 4, 155, 5⟩
def b77 : Band := ⟨⟨1,0,0⟩, ⟨0,5,8⟩, 5, 201, 5⟩
def b78 : Band := ⟨⟨1,0,0⟩, ⟨1,5,8⟩, 2, 45, 5⟩
def b79 : Band := ⟨⟨1,0,0⟩, ⟨1,5,8⟩, 3, 99, 5⟩
def b80 : Band := ⟨⟨1,0,0⟩, ⟨1,5,8⟩, 4, 147, 5⟩
def b81 : Band := ⟨⟨1,0,0⟩, ⟨1,5,8⟩, 5, 191, 5⟩
def b82 : Band := ⟨⟨1,0,0⟩, ⟨1,4,7⟩, 3, 92, 5⟩
def b83 : Band := ⟨⟨1,0,0⟩, ⟨1,4,7⟩, 4, 144, 5⟩
def b84 : Band := ⟨⟨1,0,0⟩, ⟨1,4,7⟩, 5, 192, 5⟩
def b85 : Band := ⟨⟨1,0,0⟩, ⟨0,3,5⟩, 2, 50, 4⟩
def b86 : Band := ⟨⟨1,0,0⟩, ⟨0,3,5⟩, 3, 104, 4⟩
def b87 : Band := ⟨⟨1,0,0⟩, ⟨0,3,5⟩, 4, 156, 4⟩
def b88 : Band := ⟨⟨1,0,0⟩, ⟨0,5,6⟩, 1, 14, 3⟩
def b89 : Band := ⟨⟨1,0,0⟩, ⟨0,5,6⟩, 2, 68, 3⟩
def b90 : Band := ⟨⟨1,0,0⟩, ⟨0,5,6⟩, 3, 117, 3⟩
def b91 : Band := ⟨⟨1,0,0⟩, ⟨0,5,6⟩, 4, 163, 3⟩
def b92 : Band := ⟨⟨1,0,0⟩, ⟨1,4,5⟩, 2, 61, 3⟩
def b93 : Band := ⟨⟨1,0,0⟩, ⟨1,4,5⟩, 3, 113, 3⟩
def b94 : Band := ⟨⟨1,0,0⟩, ⟨1,4,5⟩, 4, 162, 3⟩
def b95 : Band := ⟨⟨1,0,0⟩, ⟨1,3,3⟩, 1, 19, 2⟩
def b96 : Band := ⟨⟨1,0,0⟩, ⟨1,3,3⟩, 2, 73, 2⟩
def b97 : Band := ⟨⟨1,0,0⟩, ⟨1,3,3⟩, 3, 122, 2⟩
def b98 : Band := ⟨⟨1,0,0⟩, ⟨1,3,3⟩, 4, 168, 2⟩
def b99 : Band := ⟨⟨1,0,0⟩, ⟨0,5,4⟩, 0, -24, 1⟩
def b100 : Band := ⟨⟨1,0,0⟩, ⟨0,5,4⟩, 1, 30, 1⟩
def b101 : Band := ⟨⟨1,0,0⟩, ⟨0,5,4⟩, 2, 79, 1⟩
def b102 : Band := ⟨⟨1,0,0⟩, ⟨0,5,4⟩, 3, 125, 1⟩
def b103 : Band := ⟨⟨1,0,0⟩, ⟨1,4,4⟩, 1, 7, 2⟩
def b104 : Band := ⟨⟨1,0,0⟩, ⟨1,4,4⟩, 2, 61, 2⟩
def b105 : Band := ⟨⟨1,0,0⟩, ⟨1,4,4⟩, 3, 113, 2⟩
def b106 : Band := ⟨⟨1,0,0⟩, ⟨0,4,2⟩, 0, -31, 1⟩
def b107 : Band := ⟨⟨1,0,0⟩, ⟨0,4,2⟩, 1, 23, 1⟩
def b108 : Band := ⟨⟨1,0,0⟩, ⟨0,4,2⟩, 2, 75, 1⟩
def b109 : Band := ⟨⟨1,0,0⟩, ⟨0,3,4⟩, 2, 66, 3⟩
def b110 : Band := ⟨⟨1,0,0⟩, ⟨0,3,4⟩, 3, 118, 3⟩
def b111 : Band := ⟨⟨1,0,0⟩, ⟨0,3,4⟩, 4, 166, 3⟩
def b112 : Band := ⟨⟨1,0,0⟩, ⟨0,3,1⟩, 0, -16, 1⟩
def b113 : Band := ⟨⟨1,0,0⟩, ⟨0,3,1⟩, 1, 38, 1⟩
def b114 : Band := ⟨⟨1,0,0⟩, ⟨0,3,1⟩, 2, 86, 1⟩
def b115 : Band := ⟨⟨1,0,0⟩, ⟨0,3,1⟩, 3, 130, 1⟩
def b116 : Band := ⟨⟨1,0,0⟩, ⟨1,2,2⟩, 2, 66, 2⟩
def b117 : Band := ⟨⟨1,0,0⟩, ⟨1,2,2⟩, 3, 118, 2⟩
def b118 : Band := ⟨⟨1,0,0⟩, ⟨1,2,2⟩, 4, 168, 2⟩
def b119 : Band := ⟨⟨1,0,0⟩, ⟨0,5,3⟩, 0, -31, 1⟩
def b120 : Band := ⟨⟨1,0,0⟩, ⟨0,5,3⟩, 1, 23, 1⟩
def b121 : Band := ⟨⟨1,0,0⟩, ⟨0,5,3⟩, 2, 75, 1⟩
def b122 : Band := ⟨⟨0,5,8⟩, ⟨0,0,0⟩, 2, 64, 5⟩
def b123 : Band := ⟨⟨0,5,8⟩, ⟨0,0,0⟩, 3, 118, 5⟩
def b124 : Band := ⟨⟨0,5,8⟩, ⟨0,0,0⟩, 4, 165, 5⟩
def b125 : Band := ⟨⟨0,5,8⟩, ⟨1,0,0⟩, 2, 52, 5⟩
def b126 : Band := ⟨⟨0,5,8⟩, ⟨1,0,0⟩, 3, 106, 5⟩
def b127 : Band := ⟨⟨0,5,8⟩, ⟨1,0,0⟩, 4, 155, 5⟩
def b128 : Band := ⟨⟨0,5,8⟩, ⟨1,0,0⟩, 5, 201, 5⟩
def b129 : Band := ⟨⟨0,5,8⟩, ⟨0,5,8⟩, 4, 118, 9⟩
def b130 : Band := ⟨⟨0,5,8⟩, ⟨1,5,8⟩, 4, 111, 9⟩
def b131 : Band := ⟨⟨0,5,8⟩, ⟨1,4,7⟩, 5, 158, 9⟩
def b132 : Band := ⟨⟨0,5,8⟩, ⟨0,3,5⟩, 4, 116, 8⟩
def b133 : Band := ⟨⟨0,5,8⟩, ⟨0,5,6⟩, 3, 80, 7⟩
def b134 : Band := ⟨⟨0,5,8⟩, ⟨1,4,5⟩, 4, 127, 7⟩
def b135 : Band := ⟨⟨0,5,8⟩, ⟨1,3,3⟩, 3, 85, 6⟩
def b136 : Band := ⟨⟨0,5,8⟩, ⟨0,5,4⟩, 2, 42, 5⟩
def b137 : Band := ⟨⟨0,5,8⟩, ⟨1,4,4⟩, 3, 73, 6⟩
def b138 : Band := ⟨⟨0,5,8⟩, ⟨0,4,2⟩, 2, 35, 5⟩
def b139 : Band := ⟨⟨0,5,8⟩, ⟨0,3,4⟩, 4, 132, 7⟩
def b140 : Band := ⟨⟨0,5,8⟩, ⟨0,3,1⟩, 2, 50, 5⟩
def b141 : Band := ⟨⟨0,5,8⟩, ⟨1,2,2⟩, 4, 132, 6⟩
def b142 : Band := ⟨⟨0,5,8⟩, ⟨0,5,3⟩, 2, 35, 5⟩
def b143 : Band := ⟨⟨1,5,8⟩, ⟨0,0,0⟩, 2, 58, 5⟩
def b144 : Band := ⟨⟨1,5,8⟩, ⟨0,0,0⟩, 3, 111, 5⟩
def b145 : Band := ⟨⟨1,5,8⟩, ⟨0,0,0⟩, 4, 157, 5⟩
def b146 : Band := ⟨⟨1,5,8⟩, ⟨1,0,0⟩, 2, 45, 5⟩
def b147 : Band := ⟨⟨1,5,8⟩, ⟨1,0,0⟩, 3, 99, 5⟩
def b148 : Band := ⟨⟨1,5,8⟩, ⟨1,0,0⟩, 4, 147, 5⟩
def b149 : Band := ⟨⟨1,5,8⟩, ⟨1,0,0⟩, 5, 191, 5⟩
def b150 : Band := ⟨⟨1,5,8⟩, ⟨0,5,8⟩, 4, 111, 9⟩
def b151 : Band := ⟨⟨1,5,8⟩, ⟨1,5,8⟩, 4, 105, 9⟩
def b152 : Band := ⟨⟨1,5,8⟩, ⟨1,4,7⟩, 5, 151, 9⟩
def b153 : Band := ⟨⟨1,5,8⟩, ⟨0,3,5⟩, 4, 110, 8⟩
def b154 : Band := ⟨⟨1,5,8⟩, ⟨0,5,6⟩, 3, 73, 7⟩
def b155 : Band := ⟨⟨1,5,8⟩, ⟨1,4,5⟩, 4, 120, 7⟩
def b156 : Band := ⟨⟨1,5,8⟩, ⟨1,3,3⟩, 3, 79, 6⟩
def b157 : Band := ⟨⟨1,5,8⟩, ⟨0,5,4⟩, 2, 35, 5⟩
def b158 : Band := ⟨⟨1,5,8⟩, ⟨1,4,4⟩, 3, 67, 6⟩
def b159 : Band := ⟨⟨1,5,8⟩, ⟨0,4,2⟩, 2, 28, 5⟩
def b160 : Band := ⟨⟨1,5,8⟩, ⟨0,3,4⟩, 4, 125, 7⟩
def b161 : Band := ⟨⟨1,5,8⟩, ⟨0,3,1⟩, 2, 44, 5⟩
def b162 : Band := ⟨⟨1,5,8⟩, ⟨1,2,2⟩, 4, 125, 6⟩
def b163 : Band := ⟨⟨1,5,8⟩, ⟨0,5,3⟩, 2, 28, 5⟩
def b164 : Band := ⟨⟨1,4,7⟩, ⟨0,0,0⟩, 3, 104, 5⟩
def b165 : Band := ⟨⟨1,4,7⟩, ⟨0,0,0⟩, 4, 156, 5⟩
def b166 : Band := ⟨⟨1,4,7⟩, ⟨0,0,0⟩, 5, 203, 5⟩
def b167 : Band := ⟨⟨1,4,7⟩, ⟨1,0,0⟩, 3, 92, 5⟩
def b168 : Band := ⟨⟨1,4,7⟩, ⟨1,0,0⟩, 4, 144, 5⟩
def b169 : Band := ⟨⟨1,4,7⟩, ⟨1,0,0⟩, 5, 192, 5⟩
def b170 : Band := ⟨⟨1,4,7⟩, ⟨0,5,8⟩, 5, 158, 9⟩
def b171 : Band := ⟨⟨1,4,7⟩, ⟨1,5,8⟩, 5, 151, 9⟩
def b172 : Band := ⟨⟨1,4,7⟩, ⟨0,5,6⟩, 4, 120, 7⟩
def b173 : Band := ⟨⟨1,4,7⟩, ⟨1,3,3⟩, 4, 125, 6⟩
def b174 : Band := ⟨⟨1,4,7⟩, ⟨0,5,4⟩, 3, 82, 5⟩
def b175 : Band := ⟨⟨1,4,7⟩, ⟨0,3,1⟩, 3, 90, 5⟩
def b176 : Band := ⟨⟨0,3,5⟩, ⟨0,0,0⟩, 2, 63, 4⟩
def b177 : Band := ⟨⟨0,3,5⟩, ⟨0,0,0⟩, 3, 116, 4⟩
def b178 : Band := ⟨⟨0,3,5⟩, ⟨0,0,0⟩, 4, 168, 4⟩
def b179 : Band := ⟨⟨0,3,5⟩, ⟨1,0,0⟩, 2, 50, 4⟩
def b180 : Band := ⟨⟨0,3,5⟩, ⟨1,0,0⟩, 3, 104, 4⟩
def b181 : Band := ⟨⟨0,3,5⟩, ⟨1,0,0⟩, 4, 156, 4⟩
def b182 : Band := ⟨⟨0,3,5⟩, ⟨0,5,8⟩, 4, 116, 8⟩
def b183 : Band := ⟨⟨0,3,5⟩, ⟨1,5,8⟩, 4, 110, 8⟩
def b184 : Band := ⟨⟨0,3,5⟩, ⟨0,5,6⟩, 3, 78, 6⟩
def b185 : Band := ⟨⟨0,3,5⟩, ⟨1,3,3⟩, 3, 84, 5⟩
def b186 : Band := ⟨⟨0,3,5⟩, ⟨0,5,4⟩, 2, 40, 4⟩
def b187 : Band := ⟨⟨0,3,5⟩, ⟨0,3,1⟩, 2, 49, 4⟩
def b188 : Band := ⟨⟨0,5,6⟩, ⟨0,0,0⟩, 1, 26, 3⟩
def b189 : Band := ⟨⟨0,5,6⟩, ⟨0,0,0⟩, 2, 80, 3⟩
def b190 : Band := ⟨⟨0,5,6⟩, ⟨0,0,0⟩, 3, 127, 3⟩
def b191 : Band := ⟨⟨0,5,6⟩, ⟨1,0,0⟩, 1, 14, 3⟩
def b192 : Band := ⟨⟨0,5,6⟩, ⟨1,0,0⟩, 2, 68, 3⟩
def b193 : Band := ⟨⟨0,5,6⟩, ⟨1,0,0⟩, 3, 117, 3⟩
def b194 : Band := ⟨⟨0,5,6⟩, ⟨1,0,0⟩, 4, 163, 3⟩
def b195 : Band := ⟨⟨0,5,6⟩, ⟨0,5,8⟩, 3, 80, 7⟩
def b196 : Band := ⟨⟨0,5,6⟩, ⟨1,5,8⟩, 3, 73, 7⟩
def b197 : Band := ⟨⟨0,5,6⟩, ⟨1,4,7⟩, 4, 120, 7⟩
def b198 : Band := ⟨⟨0,5,6⟩, ⟨0,3,5⟩, 3, 78, 6⟩
def b199 : Band := ⟨⟨0,5,6⟩, ⟨0,5,6⟩, 2, 42, 5⟩
def b200 : Band := ⟨⟨0,5,6⟩, ⟨1,4,5⟩, 3, 89, 5⟩
def b201 : Band := ⟨⟨0,5,6⟩, ⟨1,3,3⟩, 2, 47, 4⟩
def b202 : Band := ⟨⟨0,5,6⟩, ⟨0,5,4⟩, 1, 4, 3⟩
def b203 : Band := ⟨⟨0,5,6⟩, ⟨1,4,4⟩, 2, 35, 4⟩
def b204 : Band := ⟨⟨0,5,6⟩, ⟨0,4,2⟩, 1, -3, 3⟩
def b205 : Band := ⟨⟨0,5,6⟩, ⟨0,3,4⟩, 3, 94, 5⟩
def b206 : Band := ⟨⟨0,5,6⟩, ⟨0,3,1⟩, 1, 12, 3⟩
def b207 : Band := ⟨⟨0,5,6⟩, ⟨1,2,2⟩, 3, 94, 4⟩
def b208 : Band := ⟨⟨0,5,6⟩, ⟨0,5,3⟩, 1, -3, 3⟩
def b209 : Band := ⟨⟨1,4,5⟩, ⟨0,0,0⟩, 2, 73, 3⟩
def b210 : Band := ⟨⟨1,4,5⟩, ⟨0,0,0⟩, 3, 125, 3⟩
def b211 : Band := ⟨⟨1,4,5⟩, ⟨0,0,0⟩, 4, 173, 3⟩
def b212 : Band := ⟨⟨1,4,5⟩, ⟨1,0,0⟩, 2, 61, 3⟩
def b213 : Band := ⟨⟨1,4,5⟩, ⟨1,0,0⟩, 3, 113, 3⟩
def b214 : Band := ⟨⟨1,4,5⟩, ⟨1,0,0⟩, 4, 162, 3⟩
def b215 : Band := ⟨⟨1,4,5⟩, ⟨0,5,8⟩, 4, 127, 7⟩
def b216 : Band := ⟨⟨1,4,5⟩, ⟨1,5,8⟩, 4, 120, 7⟩
def b217 : Band := ⟨⟨1,4,5⟩, ⟨0,5,6⟩, 3, 89, 5⟩
def b218 : Band := ⟨⟨1,4,5⟩, ⟨1,3,3⟩, 3, 94, 4⟩
def b219 : Band := ⟨⟨1,4,5⟩, ⟨0,5,4⟩, 2, 51, 3⟩
def b220 : Band := ⟨⟨1,4,5⟩, ⟨0,3,1⟩, 2, 59, 3⟩
def b221 : Band := ⟨⟨1,3,3⟩, ⟨0,0,0⟩, 1, 32, 2⟩
def b222 : Band := ⟨⟨1,3,3⟩, ⟨0,0,0⟩, 2, 85, 2⟩
def b223 : Band := ⟨⟨1,3,3⟩, ⟨0,0,0⟩, 3, 132, 2⟩
def b224 : Band := ⟨⟨1,3,3⟩, ⟨1,0,0⟩, 1, 19, 2⟩
def b225 : Band := ⟨⟨1,3,3⟩, ⟨1,0,0⟩, 2, 73, 2⟩
def b226 : Band := ⟨⟨1,3,3⟩, ⟨1,0,0⟩, 3, 122, 2⟩
def b227 : Band := ⟨⟨1,3,3⟩, ⟨1,0,0⟩, 4, 168, 2⟩
def b228 : Band := ⟨⟨1,3,3⟩, ⟨0,5,8⟩, 3, 85, 6⟩
def b229 : Band := ⟨⟨1,3,3⟩, ⟨1,5,8⟩, 3, 79, 6⟩
def b230 : Band := ⟨⟨1,3,3⟩, ⟨1,4,7⟩, 4, 125, 6⟩
def b231 : Band := ⟨⟨1,3,3⟩, ⟨0,3,5⟩, 3, 84, 5⟩
def b232 : Band := ⟨⟨1,3,3⟩, ⟨0,5,6⟩, 2, 47, 4⟩
def b233 : Band := ⟨⟨1,3,3⟩, ⟨1,4,5⟩, 3, 94, 4⟩
def b234 : Band := ⟨⟨1,3,3⟩, ⟨1,3,3⟩, 2, 55, 3⟩
def b235 : Band := ⟨⟨1,3,3⟩, ⟨0,5,4⟩, 1, 9, 2⟩
def b236 : Band := ⟨⟨1,3,3⟩, ⟨1,4,4⟩, 2, 43, 3⟩
def b237 : Band := ⟨⟨1,3,3⟩, ⟨0,4,2⟩, 1, 2, 2⟩
def b238 : Band := ⟨⟨1,3,3⟩, ⟨0,3,4⟩, 3, 99, 4⟩
def b239 : Band := ⟨⟨1,3,3⟩, ⟨0,3,1⟩, 1, 20, 2⟩
def b240 : Band := ⟨⟨1,3,3⟩, ⟨1,2,2⟩, 3, 99, 3⟩
def b241 : Band := ⟨⟨1,3,3⟩, ⟨0,5,3⟩, 1, 2, 2⟩
def b242 : Band := ⟨⟨0,5,4⟩, ⟨0,0,0⟩, 0, -12, 1⟩
def b243 : Band := ⟨⟨0,5,4⟩, ⟨0,0,0⟩, 1, 42, 1⟩
def b244 : Band := ⟨⟨0,5,4⟩, ⟨0,0,0⟩, 2, 89, 1⟩
def b245 : Band := ⟨⟨0,5,4⟩, ⟨1,0,0⟩, 0, -24, 1⟩
def b246 : Band := ⟨⟨0,5,4⟩, ⟨1,0,0⟩, 1, 30, 1⟩
def b247 : Band := ⟨⟨0,5,4⟩, ⟨1,0,0⟩, 2, 79, 1⟩
def b248 : Band := ⟨⟨0,5,4⟩, ⟨1,0,0⟩, 3, 125, 1⟩
def b249 : Band := ⟨⟨0,5,4⟩, ⟨0,5,8⟩, 2, 42, 5⟩
def b250 : Band := ⟨⟨0,5,4⟩, ⟨1,5,8⟩, 2, 35, 5⟩
def b251 : Band := ⟨⟨0,5,4⟩, ⟨1,4,7⟩, 3, 82, 5⟩
def b252 : Band := ⟨⟨0,5,4⟩, ⟨0,3,5⟩, 2, 40, 4⟩
def b253 : Band := ⟨⟨0,5,4⟩, ⟨0,5,6⟩, 1, 4, 3⟩
def b254 : Band := ⟨⟨0,5,4⟩, ⟨1,4,5⟩, 2, 51, 3⟩
def b255 : Band := ⟨⟨0,5,4⟩, ⟨1,3,3⟩, 1, 9, 2⟩
def b256 : Band := ⟨⟨0,5,4⟩, ⟨0,5,4⟩, 0, -34, 1⟩
def b257 : Band := ⟨⟨0,5,4⟩, ⟨1,4,4⟩, 1, -3, 2⟩
def b258 : Band := ⟨⟨0,5,4⟩, ⟨0,4,2⟩, 0, -41, 1⟩
def b259 : Band := ⟨⟨0,5,4⟩, ⟨0,3,4⟩, 2, 56, 3⟩
def b260 : Band := ⟨⟨0,5,4⟩, ⟨0,3,1⟩, 0, -26, 1⟩
def b261 : Band := ⟨⟨0,5,4⟩, ⟨1,2,2⟩, 2, 56, 2⟩
def b262 : Band := ⟨⟨0,5,4⟩, ⟨0,5,3⟩, 0, -41, 1⟩
def b263 : Band := ⟨⟨1,4,4⟩, ⟨0,0,0⟩, 1, 20, 2⟩
def b264 : Band := ⟨⟨1,4,4⟩, ⟨0,0,0⟩, 2, 73, 2⟩
def b265 : Band := ⟨⟨1,4,4⟩, ⟨0,0,0⟩, 3, 125, 2⟩
def b266 : Band := ⟨⟨1,4,4⟩, ⟨1,0,0⟩, 1, 7, 2⟩
def b267 : Band := ⟨⟨1,4,4⟩, ⟨1,0,0⟩, 2, 61, 2⟩
def b268 : Band := ⟨⟨1,4,4⟩, ⟨1,0,0⟩, 3, 113, 2⟩
def b269 : Band := ⟨⟨1,4,4⟩, ⟨0,5,8⟩, 3, 73, 6⟩
def b270 : Band := ⟨⟨1,4,4⟩, ⟨1,5,8⟩, 3, 67, 6⟩
def b271 : Band := ⟨⟨1,4,4⟩, ⟨0,5,6⟩, 2, 35, 4⟩
def b272 : Band := ⟨⟨1,4,4⟩, ⟨1,3,3⟩, 2, 43, 3⟩
def b273 : Band := ⟨⟨1,4,4⟩, ⟨0,5,4⟩, 1, -3, 2⟩
def b274 : Band := ⟨⟨1,4,4⟩, ⟨0,3,1⟩, 1, 8, 2⟩
def b275 : Band := ⟨⟨0,4,2⟩, ⟨0,0,0⟩, 0, -19, 1⟩
def b276 : Band := ⟨⟨0,4,2⟩, ⟨0,0,0⟩, 1, 35, 1⟩
def b277 : Band := ⟨⟨0,4,2⟩, ⟨0,0,0⟩, 2, 87, 1⟩
def b278 : Band := ⟨⟨0,4,2⟩, ⟨1,0,0⟩, 0, -31, 1⟩
def b279 : Band := ⟨⟨0,4,2⟩, ⟨1,0,0⟩, 1, 23, 1⟩
def b280 : Band := ⟨⟨0,4,2⟩, ⟨1,0,0⟩, 2, 75, 1⟩
def b281 : Band := ⟨⟨0,4,2⟩, ⟨0,5,8⟩, 2, 35, 5⟩
def b282 : Band := ⟨⟨0,4,2⟩, ⟨1,5,8⟩, 2, 28, 5⟩
def b283 : Band := ⟨⟨0,4,2⟩, ⟨0,5,6⟩, 1, -3, 3⟩
def b284 : Band := ⟨⟨0,4,2⟩, ⟨1,3,3⟩, 1, 2, 2⟩
def b285 : Band := ⟨⟨0,4,2⟩, ⟨0,5,4⟩, 0, -41, 1⟩
def b286 : Band := ⟨⟨0,4,2⟩, ⟨0,3,1⟩, 0, -33, 1⟩
def b287 : Band := ⟨⟨0,3,4⟩, ⟨0,0,0⟩, 2, 78, 3⟩
def b288 : Band := ⟨⟨0,3,4⟩, ⟨0,0,0⟩, 3, 130, 3⟩
def b289 : Band := ⟨⟨0,3,4⟩, ⟨0,0,0⟩, 4, 177, 3⟩
def b290 : Band := ⟨⟨0,3,4⟩, ⟨1,0,0⟩, 2, 66, 3⟩
def b291 : Band := ⟨⟨0,3,4⟩, ⟨1,0,0⟩, 3, 118, 3⟩
def b292 : Band := ⟨⟨0,3,4⟩, ⟨1,0,0⟩, 4, 166, 3⟩
def b293 : Band := ⟨⟨0,3,4⟩, ⟨0,5,8⟩, 4, 132, 7⟩
def b294 : Band := ⟨⟨0,3,4⟩, ⟨1,5,8⟩, 4, 125, 7⟩
def b295 : Band := ⟨⟨0,3,4⟩, ⟨0,5,6⟩, 3, 94, 5⟩
def b296 : Band := ⟨⟨0,3,4⟩, ⟨1,3,3⟩, 3, 99, 4⟩
def b297 : Band := ⟨⟨0,3,4⟩, ⟨0,5,4⟩, 2, 56, 3⟩
def b298 : Band := ⟨⟨0,3,4⟩, ⟨0,3,1⟩, 2, 64, 3⟩
def b299 : Band := ⟨⟨0,3,1⟩, ⟨0,0,0⟩, 0, -3, 1⟩
def b300 : Band := ⟨⟨0,3,1⟩, ⟨0,0,0⟩, 1, 50, 1⟩
def b301 : Band := ⟨⟨0,3,1⟩, ⟨0,0,0⟩, 2, 96, 1⟩
def b302 : Band := ⟨⟨0,3,1⟩, ⟨1,0,0⟩, 0, -16, 1⟩
def b303 : Band := ⟨⟨0,3,1⟩, ⟨1,0,0⟩, 1, 38, 1⟩
def b304 : Band := ⟨⟨0,3,1⟩, ⟨1,0,0⟩, 2, 86, 1⟩
def b305 : Band := ⟨⟨0,3,1⟩, ⟨1,0,0⟩, 3, 130, 1⟩
def b306 : Band := ⟨⟨0,3,1⟩, ⟨0,5,8⟩, 2, 50, 5⟩
def b307 : Band := ⟨⟨0,3,1⟩, ⟨1,5,8⟩, 2, 44, 5⟩
def b308 : Band := ⟨⟨0,3,1⟩, ⟨1,4,7⟩, 3, 90, 5⟩
def b309 : Band := ⟨⟨0,3,1⟩, ⟨0,3,5⟩, 2, 49, 4⟩
def b310 : Band := ⟨⟨0,3,1⟩, ⟨0,5,6⟩, 1, 12, 3⟩
def b311 : Band := ⟨⟨0,3,1⟩, ⟨1,4,5⟩, 2, 59, 3⟩
def b312 : Band := ⟨⟨0,3,1⟩, ⟨1,3,3⟩, 1, 20, 2⟩
def b313 : Band := ⟨⟨0,3,1⟩, ⟨0,5,4⟩, 0, -26, 1⟩
def b314 : Band := ⟨⟨0,3,1⟩, ⟨1,4,4⟩, 1, 8, 2⟩
def b315 : Band := ⟨⟨0,3,1⟩, ⟨0,4,2⟩, 0, -33, 1⟩
def b316 : Band := ⟨⟨0,3,1⟩, ⟨0,3,4⟩, 2, 64, 3⟩
def b317 : Band := ⟨⟨0,3,1⟩, ⟨0,3,1⟩, 0, -15, 1⟩
def b318 : Band := ⟨⟨0,3,1⟩, ⟨1,2,2⟩, 2, 64, 2⟩
def b319 : Band := ⟨⟨0,3,1⟩, ⟨0,5,3⟩, 0, -33, 1⟩
def b320 : Band := ⟨⟨1,2,2⟩, ⟨0,0,0⟩, 2, 78, 2⟩
def b321 : Band := ⟨⟨1,2,2⟩, ⟨0,0,0⟩, 3, 130, 2⟩
def b322 : Band := ⟨⟨1,2,2⟩, ⟨0,0,0⟩, 4, 178, 2⟩
def b323 : Band := ⟨⟨1,2,2⟩, ⟨1,0,0⟩, 2, 66, 2⟩
def b324 : Band := ⟨⟨1,2,2⟩, ⟨1,0,0⟩, 3, 118, 2⟩
def b325 : Band := ⟨⟨1,2,2⟩, ⟨1,0,0⟩, 4, 168, 2⟩
def b326 : Band := ⟨⟨1,2,2⟩, ⟨0,5,8⟩, 4, 132, 6⟩
def b327 : Band := ⟨⟨1,2,2⟩, ⟨1,5,8⟩, 4, 125, 6⟩
def b328 : Band := ⟨⟨1,2,2⟩, ⟨0,5,6⟩, 3, 94, 4⟩
def b329 : Band := ⟨⟨1,2,2⟩, ⟨1,3,3⟩, 3, 99, 3⟩
def b330 : Band := ⟨⟨1,2,2⟩, ⟨0,5,4⟩, 2, 56, 2⟩
def b331 : Band := ⟨⟨1,2,2⟩, ⟨0,3,1⟩, 2, 64, 2⟩
def b332 : Band := ⟨⟨0,5,3⟩, ⟨0,0,0⟩, 0, -19, 1⟩
def b333 : Band := ⟨⟨0,5,3⟩, ⟨0,0,0⟩, 1, 35, 1⟩
def b334 : Band := ⟨⟨0,5,3⟩, ⟨0,0,0⟩, 2, 87, 1⟩
def b335 : Band := ⟨⟨0,5,3⟩, ⟨1,0,0⟩, 0, -31, 1⟩
def b336 : Band := ⟨⟨0,5,3⟩, ⟨1,0,0⟩, 1, 23, 1⟩
def b337 : Band := ⟨⟨0,5,3⟩, ⟨1,0,0⟩, 2, 75, 1⟩
def b338 : Band := ⟨⟨0,5,3⟩, ⟨0,5,8⟩, 2, 35, 5⟩
def b339 : Band := ⟨⟨0,5,3⟩, ⟨1,5,8⟩, 2, 28, 5⟩
def b340 : Band := ⟨⟨0,5,3⟩, ⟨0,5,6⟩, 1, -3, 3⟩
def b341 : Band := ⟨⟨0,5,3⟩, ⟨1,3,3⟩, 1, 2, 2⟩
def b342 : Band := ⟨⟨0,5,3⟩, ⟨0,5,4⟩, 0, -41, 1⟩
def b343 : Band := ⟨⟨0,5,3⟩, ⟨0,3,1⟩, 0, -33, 1⟩

inductive Listed : Band → Prop where
  | k0 : Listed b0
  | k1 : Listed b1
  | k2 : Listed b2
  | k3 : Listed b3
  | k4 : Listed b4
  | k5 : Listed b5
  | k6 : Listed b6
  | k7 : Listed b7
  | k8 : Listed b8
  | k9 : Listed b9
  | k10 : Listed b10
  | k11 : Listed b11
  | k12 : Listed b12
  | k13 : Listed b13
  | k14 : Listed b14
  | k15 : Listed b15
  | k16 : Listed b16
  | k17 : Listed b17
  | k18 : Listed b18
  | k19 : Listed b19
  | k20 : Listed b20
  | k21 : Listed b21
  | k22 : Listed b22
  | k23 : Listed b23
  | k24 : Listed b24
  | k25 : Listed b25
  | k26 : Listed b26
  | k27 : Listed b27
  | k28 : Listed b28
  | k29 : Listed b29
  | k30 : Listed b30
  | k31 : Listed b31
  | k32 : Listed b32
  | k33 : Listed b33
  | k34 : Listed b34
  | k35 : Listed b35
  | k36 : Listed b36
  | k37 : Listed b37
  | k38 : Listed b38
  | k39 : Listed b39
  | k40 : Listed b40
  | k41 : Listed b41
  | k42 : Listed b42
  | k43 : Listed b43
  | k44 : Listed b44
  | k45 : Listed b45
  | k46 : Listed b46
  | k47 : Listed b47
  | k48 : Listed b48
  | k49 : Listed b49
  | k50 : Listed b50
  | k51 : Listed b51
  | k52 : Listed b52
  | k53 : Listed b53
  | k54 : Listed b54
  | k55 : Listed b55
  | k56 : Listed b56
  | k57 : Listed b57
  | k58 : Listed b58
  | k59 : Listed b59
  | k60 : Listed b60
  | k61 : Listed b61
  | k62 : Listed b62
  | k63 : Listed b63
  | k64 : Listed b64
  | k65 : Listed b65
  | k66 : Listed b66
  | k67 : Listed b67
  | k68 : Listed b68
  | k69 : Listed b69
  | k70 : Listed b70
  | k71 : Listed b71
  | k72 : Listed b72
  | k73 : Listed b73
  | k74 : Listed b74
  | k75 : Listed b75
  | k76 : Listed b76
  | k77 : Listed b77
  | k78 : Listed b78
  | k79 : Listed b79
  | k80 : Listed b80
  | k81 : Listed b81
  | k82 : Listed b82
  | k83 : Listed b83
  | k84 : Listed b84
  | k85 : Listed b85
  | k86 : Listed b86
  | k87 : Listed b87
  | k88 : Listed b88
  | k89 : Listed b89
  | k90 : Listed b90
  | k91 : Listed b91
  | k92 : Listed b92
  | k93 : Listed b93
  | k94 : Listed b94
  | k95 : Listed b95
  | k96 : Listed b96
  | k97 : Listed b97
  | k98 : Listed b98
  | k99 : Listed b99
  | k100 : Listed b100
  | k101 : Listed b101
  | k102 : Listed b102
  | k103 : Listed b103
  | k104 : Listed b104
  | k105 : Listed b105
  | k106 : Listed b106
  | k107 : Listed b107
  | k108 : Listed b108
  | k109 : Listed b109
  | k110 : Listed b110
  | k111 : Listed b111
  | k112 : Listed b112
  | k113 : Listed b113
  | k114 : Listed b114
  | k115 : Listed b115
  | k116 : Listed b116
  | k117 : Listed b117
  | k118 : Listed b118
  | k119 : Listed b119
  | k120 : Listed b120
  | k121 : Listed b121
  | k122 : Listed b122
  | k123 : Listed b123
  | k124 : Listed b124
  | k125 : Listed b125
  | k126 : Listed b126
  | k127 : Listed b127
  | k128 : Listed b128
  | k129 : Listed b129
  | k130 : Listed b130
  | k131 : Listed b131
  | k132 : Listed b132
  | k133 : Listed b133
  | k134 : Listed b134
  | k135 : Listed b135
  | k136 : Listed b136
  | k137 : Listed b137
  | k138 : Listed b138
  | k139 : Listed b139
  | k140 : Listed b140
  | k141 : Listed b141
  | k142 : Listed b142
  | k143 : Listed b143
  | k144 : Listed b144
  | k145 : Listed b145
  | k146 : Listed b146
  | k147 : Listed b147
  | k148 : Listed b148
  | k149 : Listed b149
  | k150 : Listed b150
  | k151 : Listed b151
  | k152 : Listed b152
  | k153 : Listed b153
  | k154 : Listed b154
  | k155 : Listed b155
  | k156 : Listed b156
  | k157 : Listed b157
  | k158 : Listed b158
  | k159 : Listed b159
  | k160 : Listed b160
  | k161 : Listed b161
  | k162 : Listed b162
  | k163 : Listed b163
  | k164 : Listed b164
  | k165 : Listed b165
  | k166 : Listed b166
  | k167 : Listed b167
  | k168 : Listed b168
  | k169 : Listed b169
  | k170 : Listed b170
  | k171 : Listed b171
  | k172 : Listed b172
  | k173 : Listed b173
  | k174 : Listed b174
  | k175 : Listed b175
  | k176 : Listed b176
  | k177 : Listed b177
  | k178 : Listed b178
  | k179 : Listed b179
  | k180 : Listed b180
  | k181 : Listed b181
  | k182 : Listed b182
  | k183 : Listed b183
  | k184 : Listed b184
  | k185 : Listed b185
  | k186 : Listed b186
  | k187 : Listed b187
  | k188 : Listed b188
  | k189 : Listed b189
  | k190 : Listed b190
  | k191 : Listed b191
  | k192 : Listed b192
  | k193 : Listed b193
  | k194 : Listed b194
  | k195 : Listed b195
  | k196 : Listed b196
  | k197 : Listed b197
  | k198 : Listed b198
  | k199 : Listed b199
  | k200 : Listed b200
  | k201 : Listed b201
  | k202 : Listed b202
  | k203 : Listed b203
  | k204 : Listed b204
  | k205 : Listed b205
  | k206 : Listed b206
  | k207 : Listed b207
  | k208 : Listed b208
  | k209 : Listed b209
  | k210 : Listed b210
  | k211 : Listed b211
  | k212 : Listed b212
  | k213 : Listed b213
  | k214 : Listed b214
  | k215 : Listed b215
  | k216 : Listed b216
  | k217 : Listed b217
  | k218 : Listed b218
  | k219 : Listed b219
  | k220 : Listed b220
  | k221 : Listed b221
  | k222 : Listed b222
  | k223 : Listed b223
  | k224 : Listed b224
  | k225 : Listed b225
  | k226 : Listed b226
  | k227 : Listed b227
  | k228 : Listed b228
  | k229 : Listed b229
  | k230 : Listed b230
  | k231 : Listed b231
  | k232 : Listed b232
  | k233 : Listed b233
  | k234 : Listed b234
  | k235 : Listed b235
  | k236 : Listed b236
  | k237 : Listed b237
  | k238 : Listed b238
  | k239 : Listed b239
  | k240 : Listed b240
  | k241 : Listed b241
  | k242 : Listed b242
  | k243 : Listed b243
  | k244 : Listed b244
  | k245 : Listed b245
  | k246 : Listed b246
  | k247 : Listed b247
  | k248 : Listed b248
  | k249 : Listed b249
  | k250 : Listed b250
  | k251 : Listed b251
  | k252 : Listed b252
  | k253 : Listed b253
  | k254 : Listed b254
  | k255 : Listed b255
  | k256 : Listed b256
  | k257 : Listed b257
  | k258 : Listed b258
  | k259 : Listed b259
  | k260 : Listed b260
  | k261 : Listed b261
  | k262 : Listed b262
  | k263 : Listed b263
  | k264 : Listed b264
  | k265 : Listed b265
  | k266 : Listed b266
  | k267 : Listed b267
  | k268 : Listed b268
  | k269 : Listed b269
  | k270 : Listed b270
  | k271 : Listed b271
  | k272 : Listed b272
  | k273 : Listed b273
  | k274 : Listed b274
  | k275 : Listed b275
  | k276 : Listed b276
  | k277 : Listed b277
  | k278 : Listed b278
  | k279 : Listed b279
  | k280 : Listed b280
  | k281 : Listed b281
  | k282 : Listed b282
  | k283 : Listed b283
  | k284 : Listed b284
  | k285 : Listed b285
  | k286 : Listed b286
  | k287 : Listed b287
  | k288 : Listed b288
  | k289 : Listed b289
  | k290 : Listed b290
  | k291 : Listed b291
  | k292 : Listed b292
  | k293 : Listed b293
  | k294 : Listed b294
  | k295 : Listed b295
  | k296 : Listed b296
  | k297 : Listed b297
  | k298 : Listed b298
  | k299 : Listed b299
  | k300 : Listed b300
  | k301 : Listed b301
  | k302 : Listed b302
  | k303 : Listed b303
  | k304 : Listed b304
  | k305 : Listed b305
  | k306 : Listed b306
  | k307 : Listed b307
  | k308 : Listed b308
  | k309 : Listed b309
  | k310 : Listed b310
  | k311 : Listed b311
  | k312 : Listed b312
  | k313 : Listed b313
  | k314 : Listed b314
  | k315 : Listed b315
  | k316 : Listed b316
  | k317 : Listed b317
  | k318 : Listed b318
  | k319 : Listed b319
  | k320 : Listed b320
  | k321 : Listed b321
  | k322 : Listed b322
  | k323 : Listed b323
  | k324 : Listed b324
  | k325 : Listed b325
  | k326 : Listed b326
  | k327 : Listed b327
  | k328 : Listed b328
  | k329 : Listed b329
  | k330 : Listed b330
  | k331 : Listed b331
  | k332 : Listed b332
  | k333 : Listed b333
  | k334 : Listed b334
  | k335 : Listed b335
  | k336 : Listed b336
  | k337 : Listed b337
  | k338 : Listed b338
  | k339 : Listed b339
  | k340 : Listed b340
  | k341 : Listed b341
  | k342 : Listed b342
  | k343 : Listed b343

end TapeMerge.Tables
