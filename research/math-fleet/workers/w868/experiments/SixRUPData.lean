module
prelude
public import W868Draft.UnitPropagation

@[expose] public section
namespace W868.SixRUP

open Std.Sat W868.UnitPropagation

def r0 : Clause := [(0, false), (1, false), (2, false), (5, false), (6, false), (9, false)]
def r1 : Clause := [(0, false), (1, false), (3, false), (5, false), (7, false), (10, false)]
def r2 : Clause := [(0, false), (1, false), (4, false), (5, false), (8, false), (11, false)]
def r3 : Clause := [(0, false), (2, false), (3, false), (6, false), (7, false), (12, false)]
def r4 : Clause := [(0, false), (2, false), (4, false), (6, false), (8, false), (13, false)]
def r5 : Clause := [(0, false), (3, false), (4, false), (7, false), (8, false), (14, false)]
def r6 : Clause := [(1, false), (2, false), (3, false), (9, false), (10, false), (12, false)]
def r7 : Clause := [(1, false), (2, false), (4, false), (9, false), (11, false), (13, false)]
def r8 : Clause := [(1, false), (3, false), (4, false), (10, false), (11, false), (14, false)]
def r9 : Clause := [(2, false), (3, false), (4, false), (12, false), (13, false), (14, false)]
def r10 : Clause := [(5, false), (6, false), (7, false), (9, false), (10, false), (12, false)]
def r11 : Clause := [(5, false), (6, false), (8, false), (9, false), (11, false), (13, false)]
def r12 : Clause := [(5, false), (7, false), (8, false), (10, false), (11, false), (14, false)]
def r13 : Clause := [(6, false), (7, false), (8, false), (12, false), (13, false), (14, false)]
def r14 : Clause := [(9, false), (10, false), (11, false), (12, false), (13, false), (14, false)]
def r15 : Clause := [(0, true), (1, true), (2, true), (5, true), (6, true), (9, true)]
def r16 : Clause := [(0, true), (1, true), (3, true), (5, true), (7, true), (10, true)]
def r17 : Clause := [(0, true), (1, true), (5, true), (12, true)]
def r18 : Clause := [(0, true), (1, true), (4, true), (5, true), (8, true), (11, true)]
def r19 : Clause := [(0, true), (1, true), (5, true), (13, true)]
def r20 : Clause := [(0, true), (1, true), (5, true), (14, true)]
def r21 : Clause := [(0, true), (2, true), (3, true), (6, true), (7, true), (12, true)]
def r22 : Clause := [(0, true), (2, true), (6, true), (10, true)]
def r23 : Clause := [(0, true), (2, true), (4, true), (6, true), (8, true), (13, true)]
def r24 : Clause := [(0, true), (2, true), (6, true), (11, true)]
def r25 : Clause := [(0, true), (2, true), (6, true), (14, true)]
def r26 : Clause := [(0, true), (3, true), (7, true), (9, true)]
def r27 : Clause := [(0, true), (9, true), (10, true), (12, true)]
def r28 : Clause := [(0, true), (4, true), (8, true), (9, true)]
def r29 : Clause := [(0, true), (9, true), (11, true), (13, true)]
def r30 : Clause := [(0, true), (9, true), (14, true)]
def r31 : Clause := [(0, true), (3, true), (4, true), (7, true), (8, true), (14, true)]
def r32 : Clause := [(0, true), (3, true), (7, true), (11, true)]
def r33 : Clause := [(0, true), (3, true), (7, true), (13, true)]
def r34 : Clause := [(0, true), (4, true), (8, true), (10, true)]
def r35 : Clause := [(0, true), (10, true), (11, true), (14, true)]
def r36 : Clause := [(0, true), (10, true), (13, true)]
def r37 : Clause := [(0, true), (4, true), (8, true), (12, true)]
def r38 : Clause := [(0, true), (11, true), (12, true)]
def r39 : Clause := [(0, true), (12, true), (13, true), (14, true)]
def r40 : Clause := [(1, true), (2, true), (3, true), (9, true), (10, true), (12, true)]
def r41 : Clause := [(1, true), (2, true), (7, true), (9, true)]
def r42 : Clause := [(1, true), (2, true), (4, true), (9, true), (11, true), (13, true)]
def r43 : Clause := [(1, true), (2, true), (8, true), (9, true)]
def r44 : Clause := [(1, true), (2, true), (9, true), (14, true)]
def r45 : Clause := [(1, true), (3, true), (6, true), (10, true)]
def r46 : Clause := [(1, true), (6, true), (7, true), (12, true)]
def r47 : Clause := [(1, true), (4, true), (6, true), (11, true)]
def r48 : Clause := [(1, true), (6, true), (8, true), (13, true)]
def r49 : Clause := [(1, true), (6, true), (14, true)]
def r50 : Clause := [(1, true), (3, true), (4, true), (10, true), (11, true), (14, true)]
def r51 : Clause := [(1, true), (3, true), (8, true), (10, true)]
def r52 : Clause := [(1, true), (3, true), (10, true), (13, true)]
def r53 : Clause := [(1, true), (4, true), (7, true), (11, true)]
def r54 : Clause := [(1, true), (7, true), (8, true), (14, true)]
def r55 : Clause := [(1, true), (7, true), (13, true)]
def r56 : Clause := [(1, true), (4, true), (11, true), (12, true)]
def r57 : Clause := [(1, true), (8, true), (12, true)]
def r58 : Clause := [(1, true), (12, true), (13, true), (14, true)]
def r59 : Clause := [(2, true), (3, true), (5, true), (12, true)]
def r60 : Clause := [(2, true), (5, true), (7, true), (10, true)]
def r61 : Clause := [(2, true), (4, true), (5, true), (13, true)]
def r62 : Clause := [(2, true), (5, true), (8, true), (11, true)]
def r63 : Clause := [(2, true), (5, true), (14, true)]
def r64 : Clause := [(3, true), (5, true), (6, true), (9, true)]
def r65 : Clause := [(5, true), (6, true), (7, true), (9, true), (10, true), (12, true)]
def r66 : Clause := [(4, true), (5, true), (6, true), (9, true)]
def r67 : Clause := [(5, true), (6, true), (8, true), (9, true), (11, true), (13, true)]
def r68 : Clause := [(5, true), (6, true), (9, true), (14, true)]
def r69 : Clause := [(3, true), (4, true), (5, true), (14, true)]
def r70 : Clause := [(3, true), (5, true), (8, true), (11, true)]
def r71 : Clause := [(3, true), (5, true), (13, true)]
def r72 : Clause := [(4, true), (5, true), (7, true), (10, true)]
def r73 : Clause := [(5, true), (7, true), (8, true), (10, true), (11, true), (14, true)]
def r74 : Clause := [(5, true), (7, true), (10, true), (13, true)]
def r75 : Clause := [(4, true), (5, true), (12, true)]
def r76 : Clause := [(5, true), (8, true), (11, true), (12, true)]
def r77 : Clause := [(5, true), (12, true), (13, true), (14, true)]
def r78 : Clause := [(2, true), (3, true), (4, true), (12, true), (13, true), (14, true)]
def r79 : Clause := [(2, true), (3, true), (8, true), (12, true)]
def r80 : Clause := [(2, true), (3, true), (11, true), (12, true)]
def r81 : Clause := [(2, true), (4, true), (7, true), (13, true)]
def r82 : Clause := [(2, true), (7, true), (8, true), (14, true)]
def r83 : Clause := [(2, true), (7, true), (11, true)]
def r84 : Clause := [(2, true), (4, true), (10, true), (13, true)]
def r85 : Clause := [(2, true), (8, true), (10, true)]
def r86 : Clause := [(2, true), (10, true), (11, true), (14, true)]
def r87 : Clause := [(3, true), (4, true), (6, true), (14, true)]
def r88 : Clause := [(3, true), (6, true), (8, true), (13, true)]
def r89 : Clause := [(3, true), (6, true), (11, true)]
def r90 : Clause := [(4, true), (6, true), (7, true), (12, true)]
def r91 : Clause := [(6, true), (7, true), (8, true), (12, true), (13, true), (14, true)]
def r92 : Clause := [(6, true), (7, true), (11, true), (12, true)]
def r93 : Clause := [(4, true), (6, true), (10, true)]
def r94 : Clause := [(6, true), (8, true), (10, true), (13, true)]
def r95 : Clause := [(6, true), (10, true), (11, true), (14, true)]
def r96 : Clause := [(3, true), (4, true), (9, true), (14, true)]
def r97 : Clause := [(3, true), (8, true), (9, true)]
def r98 : Clause := [(3, true), (9, true), (11, true), (13, true)]
def r99 : Clause := [(4, true), (7, true), (9, true)]
def r100 : Clause := [(7, true), (8, true), (9, true), (14, true)]
def r101 : Clause := [(7, true), (9, true), (11, true), (13, true)]
def r102 : Clause := [(4, true), (9, true), (10, true), (12, true)]
def r103 : Clause := [(8, true), (9, true), (10, true), (12, true)]
def r104 : Clause := [(9, true), (10, true), (11, true), (12, true), (13, true), (14, true)]
def r105 : Clause := [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (8, false), (9, false), (12, false), (14, false)]
def r106 : Clause := [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (7, false), (9, false), (13, false), (14, false)]
def r107 : Clause := [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (8, false), (10, false), (12, false), (13, false)]
def r108 : Clause := [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (10, false), (13, false), (14, false)]
def r109 : Clause := [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (7, false), (11, false), (12, false), (13, false)]
def r110 : Clause := [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false), (11, false), (12, false), (14, false)]
def r111 : Clause := [(0, false), (1, false), (2, false), (3, false), (4, false), (6, false), (8, false), (9, false), (10, false), (14, false)]
def r112 : Clause := [(0, false), (1, false), (2, false), (3, false), (4, false), (6, false), (7, false), (9, false), (11, false), (14, false)]
def r113 : Clause := [(0, false), (1, false), (2, false), (3, false), (4, false), (6, false), (8, false), (10, false), (11, false), (12, false)]
def r114 : Clause := [(0, false), (1, false), (2, false), (3, false), (4, false), (6, false), (7, false), (10, false), (11, false), (13, false)]
def r115 : Clause := [(0, false), (1, false), (2, false), (3, false), (4, false), (7, false), (8, false), (9, false), (10, false), (13, false)]
def r116 : Clause := [(0, false), (1, false), (2, false), (3, false), (4, false), (7, false), (8, false), (9, false), (11, false), (12, false)]
def r117 : Clause := [(0, false), (1, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false), (12, false), (14, false)]
def r118 : Clause := [(0, false), (1, false), (3, false), (5, false), (6, false), (7, false), (8, false), (9, false), (13, false), (14, false)]
def r119 : Clause := [(0, false), (1, false), (4, false), (5, false), (6, false), (7, false), (8, false), (10, false), (12, false), (13, false)]
def r120 : Clause := [(0, false), (1, false), (2, false), (5, false), (6, false), (7, false), (8, false), (10, false), (13, false), (14, false)]
def r121 : Clause := [(0, false), (1, false), (3, false), (5, false), (6, false), (7, false), (8, false), (11, false), (12, false), (13, false)]
def r122 : Clause := [(0, false), (1, false), (2, false), (5, false), (6, false), (7, false), (8, false), (11, false), (12, false), (14, false)]
def r123 : Clause := [(0, false), (2, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false), (10, false), (14, false)]
def r124 : Clause := [(0, false), (2, false), (3, false), (5, false), (6, false), (7, false), (8, false), (9, false), (11, false), (14, false)]
def r125 : Clause := [(0, false), (2, false), (4, false), (5, false), (6, false), (7, false), (8, false), (10, false), (11, false), (12, false)]
def r126 : Clause := [(0, false), (2, false), (3, false), (5, false), (6, false), (7, false), (8, false), (10, false), (11, false), (13, false)]
def r127 : Clause := [(0, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false), (10, false), (13, false)]
def r128 : Clause := [(0, false), (3, false), (4, false), (5, false), (6, false), (7, false), (8, false), (9, false), (11, false), (12, false)]
def r129 : Clause := [(0, false), (1, false), (4, false), (5, false), (6, false), (9, false), (10, false), (11, false), (12, false), (14, false)]
def r130 : Clause := [(0, false), (1, false), (3, false), (5, false), (6, false), (9, false), (10, false), (11, false), (13, false), (14, false)]
def r131 : Clause := [(0, false), (1, false), (4, false), (5, false), (7, false), (9, false), (10, false), (11, false), (12, false), (13, false)]
def r132 : Clause := [(0, false), (1, false), (2, false), (5, false), (7, false), (9, false), (10, false), (11, false), (13, false), (14, false)]
def r133 : Clause := [(0, false), (1, false), (3, false), (5, false), (8, false), (9, false), (10, false), (11, false), (12, false), (13, false)]
def r134 : Clause := [(0, false), (1, false), (2, false), (5, false), (8, false), (9, false), (10, false), (11, false), (12, false), (14, false)]
def r135 : Clause := [(1, false), (2, false), (4, false), (5, false), (6, false), (7, false), (9, false), (10, false), (11, false), (14, false)]
def r136 : Clause := [(1, false), (2, false), (3, false), (5, false), (6, false), (8, false), (9, false), (10, false), (11, false), (14, false)]
def r137 : Clause := [(1, false), (2, false), (4, false), (5, false), (7, false), (8, false), (9, false), (10, false), (11, false), (12, false)]
def r138 : Clause := [(1, false), (2, false), (3, false), (5, false), (7, false), (8, false), (9, false), (10, false), (11, false), (13, false)]
def r139 : Clause := [(1, false), (3, false), (4, false), (5, false), (6, false), (7, false), (9, false), (10, false), (11, false), (13, false)]
def r140 : Clause := [(1, false), (3, false), (4, false), (5, false), (6, false), (8, false), (9, false), (10, false), (11, false), (12, false)]
def r141 : Clause := [(0, false), (2, false), (4, false), (5, false), (6, false), (9, false), (10, false), (12, false), (13, false), (14, false)]
def r142 : Clause := [(0, false), (2, false), (3, false), (5, false), (6, false), (9, false), (11, false), (12, false), (13, false), (14, false)]
def r143 : Clause := [(0, false), (2, false), (4, false), (6, false), (7, false), (9, false), (10, false), (11, false), (12, false), (13, false)]
def r144 : Clause := [(0, false), (1, false), (2, false), (6, false), (7, false), (9, false), (11, false), (12, false), (13, false), (14, false)]
def r145 : Clause := [(0, false), (2, false), (3, false), (6, false), (8, false), (9, false), (10, false), (11, false), (12, false), (13, false)]
def r146 : Clause := [(0, false), (1, false), (2, false), (6, false), (8, false), (9, false), (10, false), (12, false), (13, false), (14, false)]
def r147 : Clause := [(1, false), (2, false), (4, false), (5, false), (6, false), (7, false), (9, false), (12, false), (13, false), (14, false)]
def r148 : Clause := [(1, false), (2, false), (3, false), (5, false), (6, false), (8, false), (9, false), (12, false), (13, false), (14, false)]
def r149 : Clause := [(1, false), (2, false), (4, false), (6, false), (7, false), (8, false), (9, false), (10, false), (12, false), (13, false)]
def r150 : Clause := [(1, false), (2, false), (3, false), (6, false), (7, false), (8, false), (9, false), (11, false), (12, false), (13, false)]
def r151 : Clause := [(2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (9, false), (11, false), (12, false), (13, false)]
def r152 : Clause := [(2, false), (3, false), (4, false), (5, false), (6, false), (8, false), (9, false), (10, false), (12, false), (13, false)]
def r153 : Clause := [(0, false), (3, false), (4, false), (5, false), (7, false), (9, false), (10, false), (12, false), (13, false), (14, false)]
def r154 : Clause := [(0, false), (2, false), (3, false), (5, false), (7, false), (10, false), (11, false), (12, false), (13, false), (14, false)]
def r155 : Clause := [(0, false), (3, false), (4, false), (6, false), (7, false), (9, false), (10, false), (11, false), (12, false), (14, false)]
def r156 : Clause := [(0, false), (1, false), (3, false), (6, false), (7, false), (10, false), (11, false), (12, false), (13, false), (14, false)]
def r157 : Clause := [(0, false), (2, false), (3, false), (7, false), (8, false), (9, false), (10, false), (11, false), (12, false), (14, false)]
def r158 : Clause := [(0, false), (1, false), (3, false), (7, false), (8, false), (9, false), (10, false), (12, false), (13, false), (14, false)]
def r159 : Clause := [(1, false), (3, false), (4, false), (5, false), (6, false), (7, false), (10, false), (12, false), (13, false), (14, false)]
def r160 : Clause := [(1, false), (2, false), (3, false), (5, false), (7, false), (8, false), (10, false), (12, false), (13, false), (14, false)]
def r161 : Clause := [(1, false), (3, false), (4, false), (6, false), (7, false), (8, false), (9, false), (10, false), (12, false), (14, false)]
def r162 : Clause := [(1, false), (2, false), (3, false), (6, false), (7, false), (8, false), (10, false), (11, false), (12, false), (14, false)]
def r163 : Clause := [(2, false), (3, false), (4, false), (5, false), (6, false), (7, false), (10, false), (11, false), (12, false), (14, false)]
def r164 : Clause := [(2, false), (3, false), (4, false), (5, false), (7, false), (8, false), (9, false), (10, false), (12, false), (14, false)]
def r165 : Clause := [(0, false), (3, false), (4, false), (5, false), (8, false), (9, false), (11, false), (12, false), (13, false), (14, false)]
def r166 : Clause := [(0, false), (2, false), (4, false), (5, false), (8, false), (10, false), (11, false), (12, false), (13, false), (14, false)]
def r167 : Clause := [(0, false), (3, false), (4, false), (6, false), (8, false), (9, false), (10, false), (11, false), (13, false), (14, false)]
def r168 : Clause := [(0, false), (1, false), (4, false), (6, false), (8, false), (10, false), (11, false), (12, false), (13, false), (14, false)]
def r169 : Clause := [(0, false), (2, false), (4, false), (7, false), (8, false), (9, false), (10, false), (11, false), (13, false), (14, false)]
def r170 : Clause := [(0, false), (1, false), (4, false), (7, false), (8, false), (9, false), (11, false), (12, false), (13, false), (14, false)]
def r171 : Clause := [(1, false), (3, false), (4, false), (5, false), (6, false), (8, false), (11, false), (12, false), (13, false), (14, false)]
def r172 : Clause := [(1, false), (2, false), (4, false), (5, false), (7, false), (8, false), (11, false), (12, false), (13, false), (14, false)]
def r173 : Clause := [(1, false), (3, false), (4, false), (6, false), (7, false), (8, false), (9, false), (11, false), (13, false), (14, false)]
def r174 : Clause := [(1, false), (2, false), (4, false), (6, false), (7, false), (8, false), (10, false), (11, false), (13, false), (14, false)]
def r175 : Clause := [(2, false), (3, false), (4, false), (5, false), (6, false), (8, false), (10, false), (11, false), (13, false), (14, false)]
def r176 : Clause := [(2, false), (3, false), (4, false), (5, false), (7, false), (8, false), (9, false), (11, false), (13, false), (14, false)]
def r177 : Clause := [(7, false), (8, false), (10, false), (11, false), (12, false), (13, false), (14, false)]
def r178 : Clause := [(3, false), (7, true), (10, false), (11, false), (12, false), (13, false), (14, false)]
def r179 : Clause := [(5, false), (8, false), (10, false), (11, false), (12, false), (13, false), (14, false)]
def r180 : Clause := [(8, false), (10, false), (11, false), (12, false), (13, false), (14, false)]
def r181 : Clause := [(4, false), (10, false), (11, false), (12, false), (13, false), (14, false)]
def r182 : Clause := [(6, false), (10, false), (11, false), (12, false), (13, false), (14, false)]
def r183 : Clause := [(10, false), (11, false), (14, false), (12, false), (13, false)]
def r184 : Clause := [(8, true), (9, true), (10, true), (12, false), (13, false), (14, false)]
def r185 : Clause := [(4, true), (9, true), (10, true), (12, false), (13, false), (14, false)]
def r186 : Clause := [(7, false), (3, false), (9, true), (10, true), (12, false), (13, false), (14, false)]
def r187 : Clause := [(3, false), (9, true), (11, false), (12, false), (13, false), (14, false)]
def r188 : Clause := [(7, true), (2, true), (3, true), (4, false), (8, false), (9, true), (10, true), (11, false)]
def r189 : Clause := [(2, true), (9, true), (11, false), (12, false), (13, false), (14, false)]
def r190 : Clause := [(7, false), (9, true), (11, false), (12, false), (13, false), (14, false)]
def r191 : Clause := [(9, true), (11, false), (12, false), (13, false), (14, false)]
def r192 : Clause := [(4, false), (7, true), (2, false), (3, true), (8, false), (9, false), (10, true), (11, false), (13, false)]
def r193 : Clause := [(7, true), (2, false), (13, false), (3, true), (8, false), (9, false), (10, true), (11, false)]
def r194 : Clause := [(2, false), (3, true), (8, false), (11, false), (12, false), (13, false), (14, false)]
def r195 : Clause := [(7, false), (3, true), (8, false), (11, false), (12, false), (13, false), (14, false)]
def r196 : Clause := [(3, true), (8, false), (11, false), (12, false), (13, false), (14, false)]
def r197 : Clause := [(5, false), (2, true), (8, false), (11, false), (12, false), (13, false), (14, false)]
def r198 : Clause := [(2, true), (8, false), (11, false), (12, false), (13, false), (14, false)]
def r199 : Clause := [(8, false), (11, false), (12, false), (13, false), (14, false)]
def r200 : Clause := [(3, false), (11, false), (12, false), (13, false), (14, false)]
def r201 : Clause := [(11, false), (12, false), (14, false), (13, false)]
def r202 : Clause := [(3, true), (8, true), (10, true), (12, false), (13, false), (14, false)]
def r203 : Clause := [(8, true), (10, true), (12, false), (13, false), (14, false)]
def r204 : Clause := [(2, false), (3, false), (10, true), (12, false), (13, false), (14, false)]
def r205 : Clause := [(3, false), (10, true), (12, false), (13, false), (14, false)]
def r206 : Clause := [(10, true), (12, false), (13, false), (14, false)]
def r207 : Clause := [(3, true), (8, false), (12, false), (13, false), (14, false)]
def r208 : Clause := [(7, true), (4, true), (2, false), (3, false), (10, false), (11, true), (12, false)]
def r209 : Clause := [(2, false), (8, false), (12, false), (13, false), (14, false)]
def r210 : Clause := [(8, false), (12, false), (13, false), (14, false)]
def r211 : Clause := [(9, true), (4, true), (5, false), (7, false), (2, true), (3, false), (8, true), (10, false)]
def r212 : Clause := [(4, true), (2, true), (3, false), (8, true), (10, false), (11, true), (12, false)]
def r213 : Clause := [(9, false), (2, true), (3, false), (12, false), (13, false), (14, false)]
def r214 : Clause := [(2, true), (3, false), (12, false), (13, false), (14, false)]
def r215 : Clause := [(9, true), (4, true), (2, false), (3, false), (8, true), (10, false), (11, true), (12, false)]
def r216 : Clause := [(3, false), (12, false), (13, false), (14, false)]
def r217 : Clause := [(12, false), (13, false), (14, false)]
def r218 : Clause := [(4, true), (7, true), (3, true), (11, true), (12, true)]
def r219 : Clause := [(8, true), (3, true), (11, true), (12, true)]
def r220 : Clause := [(3, true), (10, false), (11, true), (13, false), (14, false)]
def r221 : Clause := [(4, true), (2, false), (3, false), (10, false), (11, true), (12, true)]
def r222 : Clause := [(6, false), (5, false), (4, false), (2, false), (3, false), (10, false), (0, false), (13, false), (14, false)]
def r223 : Clause := [(5, false), (2, false), (10, false), (11, true), (13, false), (14, false)]
def r224 : Clause := [(2, false), (10, false), (11, true), (13, false), (14, false)]
def r225 : Clause := [(8, true), (7, false), (3, false), (10, false), (11, true), (12, true)]
def r226 : Clause := [(10, false), (11, true), (13, false), (14, false)]
def r227 : Clause := [(2, true), (3, false), (11, true), (13, false), (14, false)]
def r228 : Clause := [(4, true), (2, false), (10, true), (11, true), (12, true)]
def r229 : Clause := [(6, false), (1, false), (5, false), (4, false), (2, false), (10, true), (0, false), (12, true), (13, false)]
def r230 : Clause := [(1, false), (5, false), (3, false), (11, true), (13, false), (14, false)]
def r231 : Clause := [(8, false), (3, false), (11, true), (13, false), (14, false)]
def r232 : Clause := [(3, false), (11, true), (13, false), (14, false)]
def r233 : Clause := [(11, true), (13, false), (14, false)]
def r234 : Clause := [(1, false), (0, false), (4, false), (2, false), (8, false), (3, true), (11, false), (13, false)]
def r235 : Clause := [(0, false), (4, false), (2, false), (8, false), (3, true), (13, false), (14, false)]
def r236 : Clause := [(1, true), (10, false), (6, true), (0, true), (8, false), (13, false), (14, false)]
def r237 : Clause := [(10, false), (6, true), (4, false), (2, false), (8, false), (3, true), (13, false), (14, false)]
def r238 : Clause := [(6, true), (4, false), (2, false), (8, false), (3, true), (13, false), (14, false)]
def r239 : Clause := [(9, false), (6, false), (0, true), (4, false), (2, false), (8, false), (11, false), (12, true), (13, false)]
def r240 : Clause := [(4, false), (2, false), (8, false), (3, true), (13, false), (14, false)]
def r241 : Clause := [(9, true), (4, true), (8, false), (13, false), (14, false)]
def r242 : Clause := [(4, true), (8, false), (13, false), (14, false)]
def r243 : Clause := [(7, true), (6, true), (2, true), (4, false), (8, false), (3, true), (11, false), (12, true)]
def r244 : Clause := [(6, true), (8, false), (3, true), (13, false), (14, false)]
def r245 : Clause := [(10, true), (9, true), (2, true), (4, false), (8, false), (3, true), (11, false), (12, true)]
def r246 : Clause := [(8, false), (3, true), (13, false), (14, false)]
def r247 : Clause := [(3, true), (13, false), (14, false)]
def r248 : Clause := [(6, true), (0, false), (4, true), (1, false), (3, false), (12, true)]
def r249 : Clause := [(4, true), (2, false), (8, true), (3, false), (12, true)]
def r250 : Clause := [(2, false), (8, true), (13, false), (14, false)]
def r251 : Clause := [(8, true), (13, false), (14, false)]
def r252 : Clause := [(7, false), (10, false), (13, false), (14, false)]
def r253 : Clause := [(9, false), (10, false), (13, false), (14, false)]
def r254 : Clause := [(10, false), (13, false), (14, false)]
def r255 : Clause := [(0, false), (2, false), (1, true), (13, false), (14, false)]
def r256 : Clause := [(2, false), (1, true), (13, false), (14, false)]
def r257 : Clause := [(0, true), (9, false), (2, true), (1, true), (10, true), (8, false), (11, false), (12, true), (13, false)]
def r258 : Clause := [(9, false), (1, true), (13, false), (14, false)]
def r259 : Clause := [(1, true), (13, false), (14, false)]
def r260 : Clause := [(0, false), (2, true), (13, false), (14, false)]
def r261 : Clause := [(2, true), (13, false), (14, false)]
def r262 : Clause := [(13, false), (14, false)]
def r263 : Clause := [(7, true), (4, false), (9, true), (1, false), (10, true), (8, false), (13, true)]
def r264 : Clause := [(9, true), (1, false), (12, true), (10, true), (8, false), (14, false)]
def r265 : Clause := [(3, true), (2, false), (9, false), (1, false), (10, true), (8, false), (13, true)]
def r266 : Clause := [(4, false), (2, false), (1, false), (12, true), (10, true), (8, false), (14, false)]
def r267 : Clause := [(2, false), (1, false), (12, true), (10, true), (8, false), (14, false)]
def r268 : Clause := [(11, true), (4, false), (2, true), (12, true), (0, false), (8, false), (14, false)]
def r269 : Clause := [(1, false), (12, true), (10, true), (8, false), (14, false)]
def r270 : Clause := [(12, true), (10, true), (8, false), (14, false)]
def r271 : Clause := [(1, true), (10, true), (8, false), (14, false)]
def r272 : Clause := [(7, true), (4, true), (1, false), (10, true), (13, true)]
def r273 : Clause := [(4, true), (10, true), (8, false), (14, false)]
def r274 : Clause := [(3, true), (2, false), (4, false), (1, false), (10, true), (8, false), (13, true)]
def r275 : Clause := [(2, false), (10, true), (8, false), (14, false)]
def r276 : Clause := [(7, true), (2, true), (4, false), (1, false), (10, true), (8, false), (13, true)]
def r277 : Clause := [(10, true), (8, false), (14, false)]
def r278 : Clause := [(3, true), (2, true), (4, false), (0, false), (1, false), (8, false), (14, false)]
def r279 : Clause := [(2, true), (4, false), (0, false), (1, false), (8, false), (14, false)]
def r280 : Clause := [(3, false), (4, false), (0, false), (1, false), (8, false), (14, false)]
def r281 : Clause := [(4, false), (0, false), (1, false), (8, false), (14, false)]
def r282 : Clause := [(11, true), (3, true), (2, false), (0, false), (1, false), (13, true)]
def r283 : Clause := [(3, true), (2, false), (0, false), (1, false), (8, false), (14, false)]
def r284 : Clause := [(9, false), (3, false), (2, false), (4, true), (0, false), (1, false), (10, false)]
def r285 : Clause := [(5, true), (9, true), (3, false), (2, false), (4, true), (0, false)]
def r286 : Clause := [(3, false), (2, false), (10, false), (4, true), (0, false), (1, false)]
def r287 : Clause := [(2, false), (0, false), (1, false), (8, false), (14, false)]
def r288 : Clause := [(0, false), (1, false), (8, false), (14, false)]
def r289 : Clause := [(3, true), (0, true), (8, false), (14, false)]
def r290 : Clause := [(7, false), (5, false), (9, false), (2, true), (0, true), (8, false), (14, false)]
def r291 : Clause := [(7, true), (2, true), (3, false), (1, false), (10, false), (14, false)]
def r292 : Clause := [(9, false), (2, true), (1, false), (8, false), (14, false)]
def r293 : Clause := [(2, true), (1, false), (8, false), (14, false)]
def r294 : Clause := [(9, true), (1, false), (8, false), (14, false)]
def r295 : Clause := [(1, false), (8, false), (14, false)]
def r296 : Clause := [(0, true), (8, false), (14, false)]
def r297 : Clause := [(4, true), (11, true), (5, false), (9, false), (7, false), (1, true), (10, false)]
def r298 : Clause := [(5, false), (9, false), (8, false), (14, false)]
def r299 : Clause := [(9, false), (8, false), (14, false)]
def r300 : Clause := [(5, true), (8, false), (14, false)]
def r301 : Clause := [(8, false), (14, false)]
def r302 : Clause := [(2, false), (6, false), (4, true), (7, false), (3, false), (0, false), (8, true)]
def r303 : Clause := [(2, true), (7, false), (5, false), (9, true), (0, false), (8, true)]
def r304 : Clause := [(1, true), (2, false), (7, false), (3, false), (0, false), (14, false)]
def r305 : Clause := [(7, false), (5, false), (9, true), (0, false), (14, false)]
def r306 : Clause := [(5, false), (9, true), (0, false), (14, false)]
def r307 : Clause := [(7, true), (5, true), (9, true), (14, false)]
def r308 : Clause := [(11, true), (9, true), (0, false), (14, false)]
def r309 : Clause := [(4, true), (5, true), (3, false), (9, true), (0, false), (13, true)]
def r310 : Clause := [(1, true), (9, true), (0, false), (14, false)]
def r311 : Clause := [(9, true), (0, false), (14, false)]
def r312 : Clause := [(1, false), (10, true), (3, false), (0, false), (14, false)]
def r313 : Clause := [(10, true), (3, false), (0, false), (14, false)]
def r314 : Clause := [(1, true), (3, false), (0, false), (14, false)]
def r315 : Clause := [(2, true), (3, false), (0, false), (14, false)]
def r316 : Clause := [(3, false), (0, false), (14, false)]
def r317 : Clause := [(1, false), (10, false), (0, false), (14, false)]
def r318 : Clause := [(10, false), (0, false), (14, false)]
def r319 : Clause := [(0, false), (14, false)]
def r320 : Clause := [(3, true), (6, false), (9, false), (5, false), (1, false), (14, false)]
def r321 : Clause := [(2, false), (3, false), (9, false), (1, false), (14, false)]
def r322 : Clause := [(6, false), (9, false), (5, false), (1, false), (14, false)]
def r323 : Clause := [(9, false), (5, false), (1, false), (14, false)]
def r324 : Clause := [(9, true), (1, false), (14, false)]
def r325 : Clause := [(1, false), (14, false)]
def r326 : Clause := [(14, false)]
def r327 : Clause := [(9, true), (8, true), (1, true)]
def r328 : Clause := [(8, true), (1, true), (10, false)]
def r329 : Clause := [(3, true), (0, false), (5, true), (8, false), (6, false)]
def r330 : Clause := [(13, true), (3, false), (0, false), (2, false), (1, true)]
def r331 : Clause := [(5, true), (1, true), (10, false)]
def r332 : Clause := [(7, true), (4, true), (13, false), (5, false), (8, false), (1, true)]
def r333 : Clause := [(0, false), (2, false), (3, false), (1, true), (10, false)]
def r334 : Clause := [(13, false), (4, true), (9, false), (1, true), (10, false)]
def r335 : Clause := [(13, true), (9, false), (1, true), (10, false)]
def r336 : Clause := [(2, false), (3, false), (1, true), (10, false)]
def r337 : Clause := [(3, false), (1, true), (10, false)]
def r338 : Clause := [(0, true), (1, true), (10, false)]
def r339 : Clause := [(9, false), (13, false), (1, true), (10, false)]
def r340 : Clause := [(13, false), (1, true), (10, false)]
def r341 : Clause := [(1, true), (10, false)]
def r342 : Clause := [(3, true), (8, false), (9, true), (13, true), (0, false), (1, false)]
def r343 : Clause := [(5, false), (4, false), (8, false), (9, true), (13, true), (0, false), (10, false)]
def r344 : Clause := [(4, false), (8, false), (9, true), (13, true), (6, false), (0, false), (10, false)]
def r345 : Clause := [(8, false), (9, true), (13, true), (6, false), (0, false), (10, false)]
def r346 : Clause := [(9, true), (13, true), (6, false), (0, false), (10, false)]
def r347 : Clause := [(5, true), (3, false), (9, false), (13, true), (10, false)]
def r348 : Clause := [(3, false), (8, true), (13, true), (6, false), (0, false), (10, false)]
def r349 : Clause := [(8, true), (13, true), (6, false), (0, false), (10, false)]
def r350 : Clause := [(12, true), (2, true), (3, true), (8, false), (13, true), (0, false), (1, false)]
def r351 : Clause := [(3, true), (13, true), (6, false), (0, false), (10, false)]
def r352 : Clause := [(13, true), (6, false), (0, false), (10, false)]
def r353 : Clause := [(5, false), (3, false), (9, false), (6, false), (0, false), (10, false)]
def r354 : Clause := [(3, false), (9, false), (6, false), (0, false), (10, false)]
def r355 : Clause := [(5, true), (3, true), (9, false), (13, false), (6, false), (0, false), (1, false)]
def r356 : Clause := [(8, true), (2, true), (5, false), (3, true), (9, false), (6, false), (10, false)]
def r357 : Clause := [(9, false), (6, false), (0, false), (10, false)]
def r358 : Clause := [(3, true), (6, false), (0, false), (10, false)]
def r359 : Clause := [(5, false), (6, false), (0, false), (10, false)]
def r360 : Clause := [(6, false), (0, false), (10, false)]
def r361 : Clause := [(3, false), (9, true), (13, false), (0, false), (10, false)]
def r362 : Clause := [(9, true), (13, false), (0, false), (10, false)]
def r363 : Clause := [(3, true), (13, false), (0, false), (10, false)]
def r364 : Clause := [(2, false), (7, true), (13, false), (0, false), (10, false)]
def r365 : Clause := [(5, false), (13, false), (0, false), (10, false)]
def r366 : Clause := [(13, false), (0, false), (10, false)]
def r367 : Clause := [(8, true), (3, false), (9, false), (0, false), (10, false)]
def r368 : Clause := [(2, false), (3, false), (9, false), (0, false), (10, false)]
def r369 : Clause := [(3, false), (9, false), (0, false), (10, false)]
def r370 : Clause := [(3, true), (13, true), (6, true), (0, false), (1, false)]
def r371 : Clause := [(0, false), (10, false)]
def r372 : Clause := [(12, false), (4, false), (5, false), (8, false), (3, false), (10, false)]
def r373 : Clause := [(4, false), (5, false), (8, false), (3, false), (10, false)]
def r374 : Clause := [(6, true), (13, false), (5, false), (8, false), (3, false), (10, false)]
def r375 : Clause := [(13, false), (5, false), (8, false), (3, false), (10, false)]
def r376 : Clause := [(5, false), (8, false), (3, false), (10, false)]
def r377 : Clause := [(5, true), (3, false), (10, false)]
def r378 : Clause := [(2, false), (13, false), (3, false), (10, false)]
def r379 : Clause := [(13, false), (3, false), (10, false)]
def r380 : Clause := [(3, false), (10, false)]
def r381 : Clause := [(13, true), (8, true), (10, false)]
def r382 : Clause := [(6, false), (5, false), (12, false), (8, true), (10, false)]
def r383 : Clause := [(6, true), (13, false), (10, false)]
def r384 : Clause := [(5, true), (8, true), (10, false)]
def r385 : Clause := [(8, true), (10, false)]
def r386 : Clause := [(11, false), (13, false), (10, false)]
def r387 : Clause := [(13, false), (10, false)]
def r388 : Clause := [(10, false)]
def r389 : Clause := [(13, true), (8, false), (3, true), (9, false)]
def r390 : Clause := [(2, true), (1, false), (5, false), (13, false), (8, false), (9, false)]
def r391 : Clause := [(11, true), (2, false), (1, false), (5, false), (3, true), (9, false)]
def r392 : Clause := [(1, false), (5, false), (8, false), (3, true), (9, false)]
def r393 : Clause := [(5, false), (8, false), (3, true), (9, false)]
def r394 : Clause := [(1, true), (5, true), (8, false), (3, true)]
def r395 : Clause := [(8, false), (3, true), (9, false)]
def r396 : Clause := [(5, true), (3, true), (9, false)]
def r397 : Clause := [(4, true), (3, true), (9, false)]
def r398 : Clause := [(3, true), (9, false)]
def r399 : Clause := [(13, true), (1, false), (5, false), (8, true), (9, false)]
def r400 : Clause := [(0, true), (13, false), (1, false), (8, true), (9, false)]
def r401 : Clause := [(1, false), (5, false), (8, true), (9, false)]
def r402 : Clause := [(5, false), (8, true), (9, false)]
def r403 : Clause := [(1, true), (5, true), (8, true), (3, false)]
def r404 : Clause := [(7, true), (8, true), (9, false)]
def r405 : Clause := [(0, false), (6, false), (8, true), (9, false)]
def r406 : Clause := [(0, true), (8, true), (9, false)]
def r407 : Clause := [(8, true), (9, false)]
def r408 : Clause := [(0, false), (6, true), (1, false), (9, false)]
def r409 : Clause := [(6, true), (1, false), (9, false)]
def r410 : Clause := [(0, true), (1, false), (9, false)]
def r411 : Clause := [(2, false), (13, false), (1, false), (9, false)]
def r412 : Clause := [(13, false), (1, false), (9, false)]
def r413 : Clause := [(2, true), (13, true), (0, false), (1, false), (8, false)]
def r414 : Clause := [(1, false), (9, false)]
def r415 : Clause := [(13, true), (9, false)]
def r416 : Clause := [(2, true), (9, false)]
def r417 : Clause := [(5, false), (9, false)]
def r418 : Clause := [(9, false)]
def r419 : Clause := [(0, true)]
def r420 : Clause := [(5, true), (8, false), (2, false), (13, false)]
def r421 : Clause := [(6, false), (8, false), (13, false), (2, false)]
def r422 : Clause := [(8, false), (2, false), (13, false)]
def r423 : Clause := [(2, false), (13, false)]
def r424 : Clause := [(13, false)]
def r425 : Clause := [(2, true)]
def r426 : Clause := [(1, true)]
def r427 : Clause := [(4, false), (6, false), (8, false)]
def r428 : Clause := [(6, false), (8, false)]
def r429 : Clause := [(8, false)]
def r430 : Clause := [(3, true)]
def r431 : Clause := [(7, true)]
def r432 : Clause := [(12, true)]
def r433 : Clause := [(6, true)]
def r434 : Clause := []
def input0_1 (a : Nat → Bool) : Prop := (r0.eval a=true) ∧ (r1.eval a=true)
def input3_4 (a : Nat → Bool) : Prop := (r3.eval a=true) ∧ (r4.eval a=true)
def input2_4 (a : Nat → Bool) : Prop := (r2.eval a=true) ∧ (input3_4 a)
def input0_4 (a : Nat → Bool) : Prop := (input0_1 a) ∧ (input2_4 a)
def input6_7 (a : Nat → Bool) : Prop := (r6.eval a=true) ∧ (r7.eval a=true)
def input5_7 (a : Nat → Bool) : Prop := (r5.eval a=true) ∧ (input6_7 a)
def input9_10 (a : Nat → Bool) : Prop := (r9.eval a=true) ∧ (r10.eval a=true)
def input8_10 (a : Nat → Bool) : Prop := (r8.eval a=true) ∧ (input9_10 a)
def input5_10 (a : Nat → Bool) : Prop := (input5_7 a) ∧ (input8_10 a)
def input0_10 (a : Nat → Bool) : Prop := (input0_4 a) ∧ (input5_10 a)
def input11_12 (a : Nat → Bool) : Prop := (r11.eval a=true) ∧ (r12.eval a=true)
def input14_15 (a : Nat → Bool) : Prop := (r14.eval a=true) ∧ (r15.eval a=true)
def input13_15 (a : Nat → Bool) : Prop := (r13.eval a=true) ∧ (input14_15 a)
def input11_15 (a : Nat → Bool) : Prop := (input11_12 a) ∧ (input13_15 a)
def input17_18 (a : Nat → Bool) : Prop := (r17.eval a=true) ∧ (r18.eval a=true)
def input16_18 (a : Nat → Bool) : Prop := (r16.eval a=true) ∧ (input17_18 a)
def input20_21 (a : Nat → Bool) : Prop := (r20.eval a=true) ∧ (r21.eval a=true)
def input19_21 (a : Nat → Bool) : Prop := (r19.eval a=true) ∧ (input20_21 a)
def input16_21 (a : Nat → Bool) : Prop := (input16_18 a) ∧ (input19_21 a)
def input11_21 (a : Nat → Bool) : Prop := (input11_15 a) ∧ (input16_21 a)
def input0_21 (a : Nat → Bool) : Prop := (input0_10 a) ∧ (input11_21 a)
def input22_23 (a : Nat → Bool) : Prop := (r22.eval a=true) ∧ (r23.eval a=true)
def input25_26 (a : Nat → Bool) : Prop := (r25.eval a=true) ∧ (r26.eval a=true)
def input24_26 (a : Nat → Bool) : Prop := (r24.eval a=true) ∧ (input25_26 a)
def input22_26 (a : Nat → Bool) : Prop := (input22_23 a) ∧ (input24_26 a)
def input28_29 (a : Nat → Bool) : Prop := (r28.eval a=true) ∧ (r29.eval a=true)
def input27_29 (a : Nat → Bool) : Prop := (r27.eval a=true) ∧ (input28_29 a)
def input31_32 (a : Nat → Bool) : Prop := (r31.eval a=true) ∧ (r32.eval a=true)
def input30_32 (a : Nat → Bool) : Prop := (r30.eval a=true) ∧ (input31_32 a)
def input27_32 (a : Nat → Bool) : Prop := (input27_29 a) ∧ (input30_32 a)
def input22_32 (a : Nat → Bool) : Prop := (input22_26 a) ∧ (input27_32 a)
def input33_34 (a : Nat → Bool) : Prop := (r33.eval a=true) ∧ (r34.eval a=true)
def input36_37 (a : Nat → Bool) : Prop := (r36.eval a=true) ∧ (r37.eval a=true)
def input35_37 (a : Nat → Bool) : Prop := (r35.eval a=true) ∧ (input36_37 a)
def input33_37 (a : Nat → Bool) : Prop := (input33_34 a) ∧ (input35_37 a)
def input39_40 (a : Nat → Bool) : Prop := (r39.eval a=true) ∧ (r40.eval a=true)
def input38_40 (a : Nat → Bool) : Prop := (r38.eval a=true) ∧ (input39_40 a)
def input42_43 (a : Nat → Bool) : Prop := (r42.eval a=true) ∧ (r43.eval a=true)
def input41_43 (a : Nat → Bool) : Prop := (r41.eval a=true) ∧ (input42_43 a)
def input38_43 (a : Nat → Bool) : Prop := (input38_40 a) ∧ (input41_43 a)
def input33_43 (a : Nat → Bool) : Prop := (input33_37 a) ∧ (input38_43 a)
def input22_43 (a : Nat → Bool) : Prop := (input22_32 a) ∧ (input33_43 a)
def input0_43 (a : Nat → Bool) : Prop := (input0_21 a) ∧ (input22_43 a)
def input44_45 (a : Nat → Bool) : Prop := (r44.eval a=true) ∧ (r45.eval a=true)
def input47_48 (a : Nat → Bool) : Prop := (r47.eval a=true) ∧ (r48.eval a=true)
def input46_48 (a : Nat → Bool) : Prop := (r46.eval a=true) ∧ (input47_48 a)
def input44_48 (a : Nat → Bool) : Prop := (input44_45 a) ∧ (input46_48 a)
def input50_51 (a : Nat → Bool) : Prop := (r50.eval a=true) ∧ (r51.eval a=true)
def input49_51 (a : Nat → Bool) : Prop := (r49.eval a=true) ∧ (input50_51 a)
def input53_54 (a : Nat → Bool) : Prop := (r53.eval a=true) ∧ (r54.eval a=true)
def input52_54 (a : Nat → Bool) : Prop := (r52.eval a=true) ∧ (input53_54 a)
def input49_54 (a : Nat → Bool) : Prop := (input49_51 a) ∧ (input52_54 a)
def input44_54 (a : Nat → Bool) : Prop := (input44_48 a) ∧ (input49_54 a)
def input55_56 (a : Nat → Bool) : Prop := (r55.eval a=true) ∧ (r56.eval a=true)
def input58_59 (a : Nat → Bool) : Prop := (r58.eval a=true) ∧ (r59.eval a=true)
def input57_59 (a : Nat → Bool) : Prop := (r57.eval a=true) ∧ (input58_59 a)
def input55_59 (a : Nat → Bool) : Prop := (input55_56 a) ∧ (input57_59 a)
def input61_62 (a : Nat → Bool) : Prop := (r61.eval a=true) ∧ (r62.eval a=true)
def input60_62 (a : Nat → Bool) : Prop := (r60.eval a=true) ∧ (input61_62 a)
def input64_65 (a : Nat → Bool) : Prop := (r64.eval a=true) ∧ (r65.eval a=true)
def input63_65 (a : Nat → Bool) : Prop := (r63.eval a=true) ∧ (input64_65 a)
def input60_65 (a : Nat → Bool) : Prop := (input60_62 a) ∧ (input63_65 a)
def input55_65 (a : Nat → Bool) : Prop := (input55_59 a) ∧ (input60_65 a)
def input44_65 (a : Nat → Bool) : Prop := (input44_54 a) ∧ (input55_65 a)
def input66_67 (a : Nat → Bool) : Prop := (r66.eval a=true) ∧ (r67.eval a=true)
def input69_70 (a : Nat → Bool) : Prop := (r69.eval a=true) ∧ (r70.eval a=true)
def input68_70 (a : Nat → Bool) : Prop := (r68.eval a=true) ∧ (input69_70 a)
def input66_70 (a : Nat → Bool) : Prop := (input66_67 a) ∧ (input68_70 a)
def input72_73 (a : Nat → Bool) : Prop := (r72.eval a=true) ∧ (r73.eval a=true)
def input71_73 (a : Nat → Bool) : Prop := (r71.eval a=true) ∧ (input72_73 a)
def input75_76 (a : Nat → Bool) : Prop := (r75.eval a=true) ∧ (r76.eval a=true)
def input74_76 (a : Nat → Bool) : Prop := (r74.eval a=true) ∧ (input75_76 a)
def input71_76 (a : Nat → Bool) : Prop := (input71_73 a) ∧ (input74_76 a)
def input66_76 (a : Nat → Bool) : Prop := (input66_70 a) ∧ (input71_76 a)
def input77_78 (a : Nat → Bool) : Prop := (r77.eval a=true) ∧ (r78.eval a=true)
def input80_81 (a : Nat → Bool) : Prop := (r80.eval a=true) ∧ (r81.eval a=true)
def input79_81 (a : Nat → Bool) : Prop := (r79.eval a=true) ∧ (input80_81 a)
def input77_81 (a : Nat → Bool) : Prop := (input77_78 a) ∧ (input79_81 a)
def input83_84 (a : Nat → Bool) : Prop := (r83.eval a=true) ∧ (r84.eval a=true)
def input82_84 (a : Nat → Bool) : Prop := (r82.eval a=true) ∧ (input83_84 a)
def input86_87 (a : Nat → Bool) : Prop := (r86.eval a=true) ∧ (r87.eval a=true)
def input85_87 (a : Nat → Bool) : Prop := (r85.eval a=true) ∧ (input86_87 a)
def input82_87 (a : Nat → Bool) : Prop := (input82_84 a) ∧ (input85_87 a)
def input77_87 (a : Nat → Bool) : Prop := (input77_81 a) ∧ (input82_87 a)
def input66_87 (a : Nat → Bool) : Prop := (input66_76 a) ∧ (input77_87 a)
def input44_87 (a : Nat → Bool) : Prop := (input44_65 a) ∧ (input66_87 a)
def input0_87 (a : Nat → Bool) : Prop := (input0_43 a) ∧ (input44_87 a)
def input88_89 (a : Nat → Bool) : Prop := (r88.eval a=true) ∧ (r89.eval a=true)
def input91_92 (a : Nat → Bool) : Prop := (r91.eval a=true) ∧ (r92.eval a=true)
def input90_92 (a : Nat → Bool) : Prop := (r90.eval a=true) ∧ (input91_92 a)
def input88_92 (a : Nat → Bool) : Prop := (input88_89 a) ∧ (input90_92 a)
def input94_95 (a : Nat → Bool) : Prop := (r94.eval a=true) ∧ (r95.eval a=true)
def input93_95 (a : Nat → Bool) : Prop := (r93.eval a=true) ∧ (input94_95 a)
def input97_98 (a : Nat → Bool) : Prop := (r97.eval a=true) ∧ (r98.eval a=true)
def input96_98 (a : Nat → Bool) : Prop := (r96.eval a=true) ∧ (input97_98 a)
def input93_98 (a : Nat → Bool) : Prop := (input93_95 a) ∧ (input96_98 a)
def input88_98 (a : Nat → Bool) : Prop := (input88_92 a) ∧ (input93_98 a)
def input99_100 (a : Nat → Bool) : Prop := (r99.eval a=true) ∧ (r100.eval a=true)
def input102_103 (a : Nat → Bool) : Prop := (r102.eval a=true) ∧ (r103.eval a=true)
def input101_103 (a : Nat → Bool) : Prop := (r101.eval a=true) ∧ (input102_103 a)
def input99_103 (a : Nat → Bool) : Prop := (input99_100 a) ∧ (input101_103 a)
def input105_106 (a : Nat → Bool) : Prop := (r105.eval a=true) ∧ (r106.eval a=true)
def input104_106 (a : Nat → Bool) : Prop := (r104.eval a=true) ∧ (input105_106 a)
def input108_109 (a : Nat → Bool) : Prop := (r108.eval a=true) ∧ (r109.eval a=true)
def input107_109 (a : Nat → Bool) : Prop := (r107.eval a=true) ∧ (input108_109 a)
def input104_109 (a : Nat → Bool) : Prop := (input104_106 a) ∧ (input107_109 a)
def input99_109 (a : Nat → Bool) : Prop := (input99_103 a) ∧ (input104_109 a)
def input88_109 (a : Nat → Bool) : Prop := (input88_98 a) ∧ (input99_109 a)
def input110_111 (a : Nat → Bool) : Prop := (r110.eval a=true) ∧ (r111.eval a=true)
def input113_114 (a : Nat → Bool) : Prop := (r113.eval a=true) ∧ (r114.eval a=true)
def input112_114 (a : Nat → Bool) : Prop := (r112.eval a=true) ∧ (input113_114 a)
def input110_114 (a : Nat → Bool) : Prop := (input110_111 a) ∧ (input112_114 a)
def input116_117 (a : Nat → Bool) : Prop := (r116.eval a=true) ∧ (r117.eval a=true)
def input115_117 (a : Nat → Bool) : Prop := (r115.eval a=true) ∧ (input116_117 a)
def input119_120 (a : Nat → Bool) : Prop := (r119.eval a=true) ∧ (r120.eval a=true)
def input118_120 (a : Nat → Bool) : Prop := (r118.eval a=true) ∧ (input119_120 a)
def input115_120 (a : Nat → Bool) : Prop := (input115_117 a) ∧ (input118_120 a)
def input110_120 (a : Nat → Bool) : Prop := (input110_114 a) ∧ (input115_120 a)
def input121_122 (a : Nat → Bool) : Prop := (r121.eval a=true) ∧ (r122.eval a=true)
def input124_125 (a : Nat → Bool) : Prop := (r124.eval a=true) ∧ (r125.eval a=true)
def input123_125 (a : Nat → Bool) : Prop := (r123.eval a=true) ∧ (input124_125 a)
def input121_125 (a : Nat → Bool) : Prop := (input121_122 a) ∧ (input123_125 a)
def input127_128 (a : Nat → Bool) : Prop := (r127.eval a=true) ∧ (r128.eval a=true)
def input126_128 (a : Nat → Bool) : Prop := (r126.eval a=true) ∧ (input127_128 a)
def input130_131 (a : Nat → Bool) : Prop := (r130.eval a=true) ∧ (r131.eval a=true)
def input129_131 (a : Nat → Bool) : Prop := (r129.eval a=true) ∧ (input130_131 a)
def input126_131 (a : Nat → Bool) : Prop := (input126_128 a) ∧ (input129_131 a)
def input121_131 (a : Nat → Bool) : Prop := (input121_125 a) ∧ (input126_131 a)
def input110_131 (a : Nat → Bool) : Prop := (input110_120 a) ∧ (input121_131 a)
def input88_131 (a : Nat → Bool) : Prop := (input88_109 a) ∧ (input110_131 a)
def input132_133 (a : Nat → Bool) : Prop := (r132.eval a=true) ∧ (r133.eval a=true)
def input135_136 (a : Nat → Bool) : Prop := (r135.eval a=true) ∧ (r136.eval a=true)
def input134_136 (a : Nat → Bool) : Prop := (r134.eval a=true) ∧ (input135_136 a)
def input132_136 (a : Nat → Bool) : Prop := (input132_133 a) ∧ (input134_136 a)
def input138_139 (a : Nat → Bool) : Prop := (r138.eval a=true) ∧ (r139.eval a=true)
def input137_139 (a : Nat → Bool) : Prop := (r137.eval a=true) ∧ (input138_139 a)
def input141_142 (a : Nat → Bool) : Prop := (r141.eval a=true) ∧ (r142.eval a=true)
def input140_142 (a : Nat → Bool) : Prop := (r140.eval a=true) ∧ (input141_142 a)
def input137_142 (a : Nat → Bool) : Prop := (input137_139 a) ∧ (input140_142 a)
def input132_142 (a : Nat → Bool) : Prop := (input132_136 a) ∧ (input137_142 a)
def input143_144 (a : Nat → Bool) : Prop := (r143.eval a=true) ∧ (r144.eval a=true)
def input146_147 (a : Nat → Bool) : Prop := (r146.eval a=true) ∧ (r147.eval a=true)
def input145_147 (a : Nat → Bool) : Prop := (r145.eval a=true) ∧ (input146_147 a)
def input143_147 (a : Nat → Bool) : Prop := (input143_144 a) ∧ (input145_147 a)
def input149_150 (a : Nat → Bool) : Prop := (r149.eval a=true) ∧ (r150.eval a=true)
def input148_150 (a : Nat → Bool) : Prop := (r148.eval a=true) ∧ (input149_150 a)
def input152_153 (a : Nat → Bool) : Prop := (r152.eval a=true) ∧ (r153.eval a=true)
def input151_153 (a : Nat → Bool) : Prop := (r151.eval a=true) ∧ (input152_153 a)
def input148_153 (a : Nat → Bool) : Prop := (input148_150 a) ∧ (input151_153 a)
def input143_153 (a : Nat → Bool) : Prop := (input143_147 a) ∧ (input148_153 a)
def input132_153 (a : Nat → Bool) : Prop := (input132_142 a) ∧ (input143_153 a)
def input154_155 (a : Nat → Bool) : Prop := (r154.eval a=true) ∧ (r155.eval a=true)
def input157_158 (a : Nat → Bool) : Prop := (r157.eval a=true) ∧ (r158.eval a=true)
def input156_158 (a : Nat → Bool) : Prop := (r156.eval a=true) ∧ (input157_158 a)
def input154_158 (a : Nat → Bool) : Prop := (input154_155 a) ∧ (input156_158 a)
def input160_161 (a : Nat → Bool) : Prop := (r160.eval a=true) ∧ (r161.eval a=true)
def input159_161 (a : Nat → Bool) : Prop := (r159.eval a=true) ∧ (input160_161 a)
def input163_164 (a : Nat → Bool) : Prop := (r163.eval a=true) ∧ (r164.eval a=true)
def input162_164 (a : Nat → Bool) : Prop := (r162.eval a=true) ∧ (input163_164 a)
def input159_164 (a : Nat → Bool) : Prop := (input159_161 a) ∧ (input162_164 a)
def input154_164 (a : Nat → Bool) : Prop := (input154_158 a) ∧ (input159_164 a)
def input166_167 (a : Nat → Bool) : Prop := (r166.eval a=true) ∧ (r167.eval a=true)
def input165_167 (a : Nat → Bool) : Prop := (r165.eval a=true) ∧ (input166_167 a)
def input169_170 (a : Nat → Bool) : Prop := (r169.eval a=true) ∧ (r170.eval a=true)
def input168_170 (a : Nat → Bool) : Prop := (r168.eval a=true) ∧ (input169_170 a)
def input165_170 (a : Nat → Bool) : Prop := (input165_167 a) ∧ (input168_170 a)
def input172_173 (a : Nat → Bool) : Prop := (r172.eval a=true) ∧ (r173.eval a=true)
def input171_173 (a : Nat → Bool) : Prop := (r171.eval a=true) ∧ (input172_173 a)
def input175_176 (a : Nat → Bool) : Prop := (r175.eval a=true) ∧ (r176.eval a=true)
def input174_176 (a : Nat → Bool) : Prop := (r174.eval a=true) ∧ (input175_176 a)
def input171_176 (a : Nat → Bool) : Prop := (input171_173 a) ∧ (input174_176 a)
def input165_176 (a : Nat → Bool) : Prop := (input165_170 a) ∧ (input171_176 a)
def input154_176 (a : Nat → Bool) : Prop := (input154_164 a) ∧ (input165_176 a)
def input132_176 (a : Nat → Bool) : Prop := (input132_153 a) ∧ (input154_176 a)
def input88_176 (a : Nat → Bool) : Prop := (input88_131 a) ∧ (input132_176 a)
def input0_176 (a : Nat → Bool) : Prop := (input0_87 a) ∧ (input88_176 a)
def Inputs (a : Nat → Bool) : Prop := input0_176 a

theorem holds_cons (a : Nat → Bool) {c : Clause} {cs : List Clause} (h : c.eval a = true) (hs : ∀ d ∈ cs, d.eval a = true) : ∀ d ∈ c :: cs, d.eval a = true := List.forall_mem_cons.mpr ⟨h,hs⟩
theorem holds_nil (a : Nat → Bool) : ∀ d ∈ ([] : List Clause), d.eval a = true := by simp
end W868.SixRUP
