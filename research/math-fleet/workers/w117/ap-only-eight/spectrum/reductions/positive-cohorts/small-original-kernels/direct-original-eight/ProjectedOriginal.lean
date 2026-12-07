import Core237
import CanonicalEight

namespace W117DirectOriginal
open Green17Bridge

theorem projected_of_original (f : Nat → Bool) (hf : counterexampleCNF.eval f = true)
    (h16 : W117Projected2071.C16 f)
    (h17 : W117Projected2071.C17 f)
    (h18 : W117Projected2071.C18 f)
    (h19 : W117Projected2071.C19 f)
    (h20 : W117Projected2071.C20 f)
    (h21 : W117Projected2071.C21 f)
    (h22 : W117Projected2071.C22 f)
    (h23 : W117Projected2071.C23 f)
    (h24 : W117Projected2071.C24 f)
    (h25 : W117Projected2071.C25 f)
    (h26 : W117Projected2071.C26 f)
    (h27 : W117Projected2071.C27 f)
    (h28 : W117Projected2071.C28 f)
    (h29 : W117Projected2071.C29 f)
    (h30 : W117Projected2071.C30 f)
    (h31 : W117Projected2071.C31 f)
    (h32 : W117Projected2071.C32 f)
    (h33 : W117Projected2071.C33 f)
    (h34 : W117Projected2071.C34 f)
    (h35 : W117Projected2071.C35 f)
    (h36 : W117Projected2071.C36 f)
    (h37 : W117Projected2071.C37 f)
    (h38 : W117Projected2071.C38 f)
    (h39 : W117Projected2071.C39 f)
    (h40 : W117Projected2071.C40 f)
    (h41 : W117Projected2071.C41 f)
    (h42 : W117Projected2071.C42 f)
    (h43 : W117Projected2071.C43 f)
    (h44 : W117Projected2071.C44 f)
    (h45 : W117Projected2071.C45 f)
    (h46 : W117Projected2071.C46 f)
    (h47 : W117Projected2071.C47 f)
    (h48 : W117Projected2071.C48 f)
    (h49 : W117Projected2071.C49 f)
    (h50 : W117Projected2071.C50 f)
    (h51 : W117Projected2071.C51 f)
    (h52 : W117Projected2071.C52 f)
    (h53 : W117Projected2071.C53 f)
    (h54 : W117Projected2071.C54 f)
    (h55 : W117Projected2071.C55 f)
    (h56 : W117Projected2071.C56 f)
    (h57 : W117Projected2071.C57 f)
    (h58 : W117Projected2071.C58 f)
    (h59 : W117Projected2071.C59 f)
    (h60 : W117Projected2071.C60 f)
    (h61 : W117Projected2071.C61 f)
    (h62 : W117Projected2071.C62 f)
    (h63 : W117Projected2071.C63 f)
    (h64 : W117Projected2071.C64 f)
    (h65 : W117Projected2071.C65 f)
    (h66 : W117Projected2071.C66 f)
    (h67 : W117Projected2071.C67 f)
    (h68 : W117Projected2071.C68 f)
    (h69 : W117Projected2071.C69 f)
    (h70 : W117Projected2071.C70 f)
    (h71 : W117Projected2071.C71 f)
    (h72 : W117Projected2071.C72 f)
    (h73 : W117Projected2071.C73 f)
    (h74 : W117Projected2071.C74 f)
    (h75 : W117Projected2071.C75 f)
    (h76 : W117Projected2071.C76 f)
    (h77 : W117Projected2071.C77 f)
    (h78 : W117Projected2071.C78 f)
    (h79 : W117Projected2071.C79 f)
    (h80 : W117Projected2071.C80 f)
    (h81 : W117Projected2071.C81 f)
    (h82 : W117Projected2071.C82 f)
    (h83 : W117Projected2071.C83 f)
    (h84 : W117Projected2071.C84 f)
    (h85 : W117Projected2071.C85 f)
    (h86 : W117Projected2071.C86 f)
    (h87 : W117Projected2071.C87 f)
    (h88 : W117Projected2071.C88 f)
    (h89 : W117Projected2071.C89 f)
    (h90 : W117Projected2071.C90 f)
    (h91 : W117Projected2071.C91 f)
    (h92 : W117Projected2071.C92 f)
    (h93 : W117Projected2071.C93 f)
    (h94 : W117Projected2071.C94 f)
    (h95 : W117Projected2071.C95 f)
    (h96 : W117Projected2071.C96 f)
    (h97 : W117Projected2071.C97 f)
    (h98 : W117Projected2071.C98 f)
    (h99 : W117Projected2071.C99 f)
    (h100 : W117Projected2071.C100 f)
    (h101 : W117Projected2071.C101 f)
    (h102 : W117Projected2071.C102 f)
    (h103 : W117Projected2071.C103 f)
    (h104 : W117Projected2071.C104 f)
    (h105 : W117Projected2071.C105 f)
    (h106 : W117Projected2071.C106 f)
    (h107 : W117Projected2071.C107 f)
    (h108 : W117Projected2071.C108 f)
    (h109 : W117Projected2071.C109 f)
    (h110 : W117Projected2071.C110 f)
    (h111 : W117Projected2071.C111 f)
    (h112 : W117Projected2071.C112 f)
    (h113 : W117Projected2071.C113 f)
    (h114 : W117Projected2071.C114 f)
    (h115 : W117Projected2071.C115 f)
    (h116 : W117Projected2071.C116 f)
    (h117 : W117Projected2071.C117 f)
    (h118 : W117Projected2071.C118 f)
    (h119 : W117Projected2071.C119 f)
    (h120 : W117Projected2071.C120 f)
    (h121 : W117Projected2071.C121 f)
    (h122 : W117Projected2071.C122 f)
    (h123 : W117Projected2071.C123 f)
    (h124 : W117Projected2071.C124 f)
    (h125 : W117Projected2071.C125 f)
    (h126 : W117Projected2071.C126 f)
    (h127 : W117Projected2071.C127 f)
    (h128 : W117Projected2071.C128 f)
    (h129 : W117Projected2071.C129 f)
    (h130 : W117Projected2071.C130 f)
    (h131 : W117Projected2071.C131 f)
    (h132 : W117Projected2071.C132 f)
    (h133 : W117Projected2071.C133 f)
    (h134 : W117Projected2071.C134 f)
    (h135 : W117Projected2071.C135 f)
    (h136 : W117Projected2071.C136 f)
    (h137 : W117Projected2071.C137 f)
    (h138 : W117Projected2071.C138 f)
    (h139 : W117Projected2071.C139 f)
    (h140 : W117Projected2071.C140 f)
    (h141 : W117Projected2071.C141 f)
    (h142 : W117Projected2071.C142 f)
    (h143 : W117Projected2071.C143 f)
    (h144 : W117Projected2071.C144 f)
    (h145 : W117Projected2071.C145 f)
    (h146 : W117Projected2071.C146 f)
    (h147 : W117Projected2071.C147 f)
    (h148 : W117Projected2071.C148 f)
    (h149 : W117Projected2071.C149 f)
    (h150 : W117Projected2071.C150 f)
    (h151 : W117Projected2071.C151 f)
    (h152 : W117Projected2071.C152 f)
    (h153 : W117Projected2071.C153 f)
    (h154 : W117Projected2071.C154 f)
    (h155 : W117Projected2071.C155 f)
    (h156 : W117Projected2071.C156 f)
    (h157 : W117Projected2071.C157 f)
    (h158 : W117Projected2071.C158 f)
    (h159 : W117Projected2071.C159 f)
    (h160 : W117Projected2071.C160 f)
    (h161 : W117Projected2071.C161 f)
    (h162 : W117Projected2071.C162 f)
    (h163 : W117Projected2071.C163 f)
    (h164 : W117Projected2071.C164 f)
    (h165 : W117Projected2071.C165 f)
    (h166 : W117Projected2071.C166 f)
    (h167 : W117Projected2071.C167 f)
    (h168 : W117Projected2071.C168 f)
    (h169 : W117Projected2071.C169 f)
    (h170 : W117Projected2071.C170 f)
    (h171 : W117Projected2071.C171 f)
    (h172 : W117Projected2071.C172 f)
    (h173 : W117Projected2071.C173 f)
    (h174 : W117Projected2071.C174 f)
    (h175 : W117Projected2071.C175 f)
    (h176 : W117Projected2071.C176 f)
    (h177 : W117Projected2071.C177 f)
    (h178 : W117Projected2071.C178 f)
    (h179 : W117Projected2071.C179 f)
    (h180 : W117Projected2071.C180 f)
    (h181 : W117Projected2071.C181 f)
    (h182 : W117Projected2071.C182 f)
    (h183 : W117Projected2071.C183 f)
    (h184 : W117Projected2071.C184 f)
    (h185 : W117Projected2071.C185 f)
    (h186 : W117Projected2071.C186 f)
    (h187 : W117Projected2071.C187 f)
    (h188 : W117Projected2071.C188 f)
    (h189 : W117Projected2071.C189 f)
    (h190 : W117Projected2071.C190 f)
    (h191 : W117Projected2071.C191 f)
    (h192 : W117Projected2071.C192 f)
    (h193 : W117Projected2071.C193 f)
    (h194 : W117Projected2071.C194 f)
    (h195 : W117Projected2071.C195 f)
    (h196 : W117Projected2071.C196 f)
    (h197 : W117Projected2071.C197 f)
    (h198 : W117Projected2071.C198 f)
    (h199 : W117Projected2071.C199 f)
    (h200 : W117Projected2071.C200 f)
    (h201 : W117Projected2071.C201 f)
    (h202 : W117Projected2071.C202 f)
    (h203 : W117Projected2071.C203 f)
    (h204 : W117Projected2071.C204 f)
    (h205 : W117Projected2071.C205 f)
    (h206 : W117Projected2071.C206 f)
    (h207 : W117Projected2071.C207 f)
    (h208 : W117Projected2071.C208 f)
    (h209 : W117Projected2071.C209 f)
    (h210 : W117Projected2071.C210 f)
    (h211 : W117Projected2071.C211 f)
    (h212 : W117Projected2071.C212 f)
    (h213 : W117Projected2071.C213 f)
    (h214 : W117Projected2071.C214 f)
    (h215 : W117Projected2071.C215 f)
    (h216 : W117Projected2071.C216 f)
    (h217 : W117Projected2071.C217 f)
    (h218 : W117Projected2071.C218 f)
    (h219 : W117Projected2071.C219 f)
    (h220 : W117Projected2071.C220 f)
    (h221 : W117Projected2071.C221 f)
    (h222 : W117Projected2071.C222 f)
    (h223 : W117Projected2071.C223 f)
    (h224 : W117Projected2071.C224 f)
    (h225 : W117Projected2071.C225 f)
    (h226 : W117Projected2071.C226 f)
    (h227 : W117Projected2071.C227 f)
    (h228 : W117Projected2071.C228 f)
    (h229 : W117Projected2071.C229 f)
    (h230 : W117Projected2071.C230 f)
    (h231 : W117Projected2071.C231 f)
    (h232 : W117Projected2071.C232 f)
    (h233 : W117Projected2071.C233 f)
    (h234 : W117Projected2071.C234 f)
    (h235 : W117Projected2071.C235 f)
    (h236 : W117Projected2071.C236 f)
    (h237 : W117Projected2071.C237 f)
    : False := by
  let m := model_of_original f hf
  exact W117Projected2071.refute f
    (m.red 235 13 (by rfl))
    (m.red 248 13 (by rfl))
    (m.red 229 16 (by rfl))
    (m.red 210 19 (by rfl))
    (m.blue 258 1 (by rfl))
    (m.blue 244 2 (by rfl))
    (m.blue 205 3 (by rfl))
    (m.blue 211 3 (by rfl))
    (m.blue 229 3 (by rfl))
    (m.blue 165 5 (by rfl))
    (m.pair 17 (by rfl))
    (m.pair 49 (by rfl))
    (m.last)
    (m.previous)
    (m.witness)
    h16
    h17
    h18
    h19
    h20
    h21
    h22
    h23
    h24
    h25
    h26
    h27
    h28
    h29
    h30
    h31
    h32
    h33
    h34
    h35
    h36
    h37
    h38
    h39
    h40
    h41
    h42
    h43
    h44
    h45
    h46
    h47
    h48
    h49
    h50
    h51
    h52
    h53
    h54
    h55
    h56
    h57
    h58
    h59
    h60
    h61
    h62
    h63
    h64
    h65
    h66
    h67
    h68
    h69
    h70
    h71
    h72
    h73
    h74
    h75
    h76
    h77
    h78
    h79
    h80
    h81
    h82
    h83
    h84
    h85
    h86
    h87
    h88
    h89
    h90
    h91
    h92
    h93
    h94
    h95
    h96
    h97
    h98
    h99
    h100
    h101
    h102
    h103
    h104
    h105
    h106
    h107
    h108
    h109
    h110
    h111
    h112
    h113
    h114
    h115
    h116
    h117
    h118
    h119
    h120
    h121
    h122
    h123
    h124
    h125
    h126
    h127
    h128
    h129
    h130
    h131
    h132
    h133
    h134
    h135
    h136
    h137
    h138
    h139
    h140
    h141
    h142
    h143
    h144
    h145
    h146
    h147
    h148
    h149
    h150
    h151
    h152
    h153
    h154
    h155
    h156
    h157
    h158
    h159
    h160
    h161
    h162
    h163
    h164
    h165
    h166
    h167
    h168
    h169
    h170
    h171
    h172
    h173
    h174
    h175
    h176
    h177
    h178
    h179
    h180
    h181
    h182
    h183
    h184
    h185
    h186
    h187
    h188
    h189
    h190
    h191
    h192
    h193
    h194
    h195
    h196
    h197
    h198
    h199
    h200
    h201
    h202
    h203
    h204
    h205
    h206
    h207
    h208
    h209
    h210
    h211
    h212
    h213
    h214
    h215
    h216
    h217
    h218
    h219
    h220
    h221
    h222
    h223
    h224
    h225
    h226
    h227
    h228
    h229
    h230
    h231
    h232
    h233
    h234
    h235
    h236
    h237

end W117DirectOriginal

#print axioms W117DirectOriginal.projected_of_original
