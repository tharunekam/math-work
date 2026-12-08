import ShortChecks00
import ShortChecks01
import ShortChecks02
import ShortChecks03
import ShortChecks04
import ShortChecks05
import ShortChecks06
import ShortChecks07
import ShortChecks08
import ShortChecks09
import ShortChecks10
import ShortChecks11
import ShortChecks12
import ShortChecks13
import ShortChecks14
import ShortChecks15
import ShortChecks16
namespace PentominoShallowDiagonal

theorem short_all : shortPrefix 194=true := by
  have h1 : shortPrefix 1=true := Bool.and_eq_true_iff.mpr ⟨rfl,short_0⟩
  have h2 : shortPrefix 2=true := Bool.and_eq_true_iff.mpr ⟨h1,short_1⟩
  have h3 : shortPrefix 3=true := Bool.and_eq_true_iff.mpr ⟨h2,short_2⟩
  have h4 : shortPrefix 4=true := Bool.and_eq_true_iff.mpr ⟨h3,short_3⟩
  have h5 : shortPrefix 5=true := Bool.and_eq_true_iff.mpr ⟨h4,short_4⟩
  have h6 : shortPrefix 6=true := Bool.and_eq_true_iff.mpr ⟨h5,short_5⟩
  have h7 : shortPrefix 7=true := Bool.and_eq_true_iff.mpr ⟨h6,short_6⟩
  have h8 : shortPrefix 8=true := Bool.and_eq_true_iff.mpr ⟨h7,short_7⟩
  have h9 : shortPrefix 9=true := Bool.and_eq_true_iff.mpr ⟨h8,short_8⟩
  have h10 : shortPrefix 10=true := Bool.and_eq_true_iff.mpr ⟨h9,short_9⟩
  have h11 : shortPrefix 11=true := Bool.and_eq_true_iff.mpr ⟨h10,short_10⟩
  have h12 : shortPrefix 12=true := Bool.and_eq_true_iff.mpr ⟨h11,short_11⟩
  have h13 : shortPrefix 13=true := Bool.and_eq_true_iff.mpr ⟨h12,short_12⟩
  have h14 : shortPrefix 14=true := Bool.and_eq_true_iff.mpr ⟨h13,short_13⟩
  have h15 : shortPrefix 15=true := Bool.and_eq_true_iff.mpr ⟨h14,short_14⟩
  have h16 : shortPrefix 16=true := Bool.and_eq_true_iff.mpr ⟨h15,short_15⟩
  have h17 : shortPrefix 17=true := Bool.and_eq_true_iff.mpr ⟨h16,short_16⟩
  have h18 : shortPrefix 18=true := Bool.and_eq_true_iff.mpr ⟨h17,short_17⟩
  have h19 : shortPrefix 19=true := Bool.and_eq_true_iff.mpr ⟨h18,short_18⟩
  have h20 : shortPrefix 20=true := Bool.and_eq_true_iff.mpr ⟨h19,short_19⟩
  have h21 : shortPrefix 21=true := Bool.and_eq_true_iff.mpr ⟨h20,short_20⟩
  have h22 : shortPrefix 22=true := Bool.and_eq_true_iff.mpr ⟨h21,short_21⟩
  have h23 : shortPrefix 23=true := Bool.and_eq_true_iff.mpr ⟨h22,short_22⟩
  have h24 : shortPrefix 24=true := Bool.and_eq_true_iff.mpr ⟨h23,short_23⟩
  have h25 : shortPrefix 25=true := Bool.and_eq_true_iff.mpr ⟨h24,short_24⟩
  have h26 : shortPrefix 26=true := Bool.and_eq_true_iff.mpr ⟨h25,short_25⟩
  have h27 : shortPrefix 27=true := Bool.and_eq_true_iff.mpr ⟨h26,short_26⟩
  have h28 : shortPrefix 28=true := Bool.and_eq_true_iff.mpr ⟨h27,short_27⟩
  have h29 : shortPrefix 29=true := Bool.and_eq_true_iff.mpr ⟨h28,short_28⟩
  have h30 : shortPrefix 30=true := Bool.and_eq_true_iff.mpr ⟨h29,short_29⟩
  have h31 : shortPrefix 31=true := Bool.and_eq_true_iff.mpr ⟨h30,short_30⟩
  have h32 : shortPrefix 32=true := Bool.and_eq_true_iff.mpr ⟨h31,short_31⟩
  have h33 : shortPrefix 33=true := Bool.and_eq_true_iff.mpr ⟨h32,short_32⟩
  have h34 : shortPrefix 34=true := Bool.and_eq_true_iff.mpr ⟨h33,short_33⟩
  have h35 : shortPrefix 35=true := Bool.and_eq_true_iff.mpr ⟨h34,short_34⟩
  have h36 : shortPrefix 36=true := Bool.and_eq_true_iff.mpr ⟨h35,short_35⟩
  have h37 : shortPrefix 37=true := Bool.and_eq_true_iff.mpr ⟨h36,short_36⟩
  have h38 : shortPrefix 38=true := Bool.and_eq_true_iff.mpr ⟨h37,short_37⟩
  have h39 : shortPrefix 39=true := Bool.and_eq_true_iff.mpr ⟨h38,short_38⟩
  have h40 : shortPrefix 40=true := Bool.and_eq_true_iff.mpr ⟨h39,short_39⟩
  have h41 : shortPrefix 41=true := Bool.and_eq_true_iff.mpr ⟨h40,short_40⟩
  have h42 : shortPrefix 42=true := Bool.and_eq_true_iff.mpr ⟨h41,short_41⟩
  have h43 : shortPrefix 43=true := Bool.and_eq_true_iff.mpr ⟨h42,short_42⟩
  have h44 : shortPrefix 44=true := Bool.and_eq_true_iff.mpr ⟨h43,short_43⟩
  have h45 : shortPrefix 45=true := Bool.and_eq_true_iff.mpr ⟨h44,short_44⟩
  have h46 : shortPrefix 46=true := Bool.and_eq_true_iff.mpr ⟨h45,short_45⟩
  have h47 : shortPrefix 47=true := Bool.and_eq_true_iff.mpr ⟨h46,short_46⟩
  have h48 : shortPrefix 48=true := Bool.and_eq_true_iff.mpr ⟨h47,short_47⟩
  have h49 : shortPrefix 49=true := Bool.and_eq_true_iff.mpr ⟨h48,short_48⟩
  have h50 : shortPrefix 50=true := Bool.and_eq_true_iff.mpr ⟨h49,short_49⟩
  have h51 : shortPrefix 51=true := Bool.and_eq_true_iff.mpr ⟨h50,short_50⟩
  have h52 : shortPrefix 52=true := Bool.and_eq_true_iff.mpr ⟨h51,short_51⟩
  have h53 : shortPrefix 53=true := Bool.and_eq_true_iff.mpr ⟨h52,short_52⟩
  have h54 : shortPrefix 54=true := Bool.and_eq_true_iff.mpr ⟨h53,short_53⟩
  have h55 : shortPrefix 55=true := Bool.and_eq_true_iff.mpr ⟨h54,short_54⟩
  have h56 : shortPrefix 56=true := Bool.and_eq_true_iff.mpr ⟨h55,short_55⟩
  have h57 : shortPrefix 57=true := Bool.and_eq_true_iff.mpr ⟨h56,short_56⟩
  have h58 : shortPrefix 58=true := Bool.and_eq_true_iff.mpr ⟨h57,short_57⟩
  have h59 : shortPrefix 59=true := Bool.and_eq_true_iff.mpr ⟨h58,short_58⟩
  have h60 : shortPrefix 60=true := Bool.and_eq_true_iff.mpr ⟨h59,short_59⟩
  have h61 : shortPrefix 61=true := Bool.and_eq_true_iff.mpr ⟨h60,short_60⟩
  have h62 : shortPrefix 62=true := Bool.and_eq_true_iff.mpr ⟨h61,short_61⟩
  have h63 : shortPrefix 63=true := Bool.and_eq_true_iff.mpr ⟨h62,short_62⟩
  have h64 : shortPrefix 64=true := Bool.and_eq_true_iff.mpr ⟨h63,short_63⟩
  have h65 : shortPrefix 65=true := Bool.and_eq_true_iff.mpr ⟨h64,short_64⟩
  have h66 : shortPrefix 66=true := Bool.and_eq_true_iff.mpr ⟨h65,short_65⟩
  have h67 : shortPrefix 67=true := Bool.and_eq_true_iff.mpr ⟨h66,short_66⟩
  have h68 : shortPrefix 68=true := Bool.and_eq_true_iff.mpr ⟨h67,short_67⟩
  have h69 : shortPrefix 69=true := Bool.and_eq_true_iff.mpr ⟨h68,short_68⟩
  have h70 : shortPrefix 70=true := Bool.and_eq_true_iff.mpr ⟨h69,short_69⟩
  have h71 : shortPrefix 71=true := Bool.and_eq_true_iff.mpr ⟨h70,short_70⟩
  have h72 : shortPrefix 72=true := Bool.and_eq_true_iff.mpr ⟨h71,short_71⟩
  have h73 : shortPrefix 73=true := Bool.and_eq_true_iff.mpr ⟨h72,short_72⟩
  have h74 : shortPrefix 74=true := Bool.and_eq_true_iff.mpr ⟨h73,short_73⟩
  have h75 : shortPrefix 75=true := Bool.and_eq_true_iff.mpr ⟨h74,short_74⟩
  have h76 : shortPrefix 76=true := Bool.and_eq_true_iff.mpr ⟨h75,short_75⟩
  have h77 : shortPrefix 77=true := Bool.and_eq_true_iff.mpr ⟨h76,short_76⟩
  have h78 : shortPrefix 78=true := Bool.and_eq_true_iff.mpr ⟨h77,short_77⟩
  have h79 : shortPrefix 79=true := Bool.and_eq_true_iff.mpr ⟨h78,short_78⟩
  have h80 : shortPrefix 80=true := Bool.and_eq_true_iff.mpr ⟨h79,short_79⟩
  have h81 : shortPrefix 81=true := Bool.and_eq_true_iff.mpr ⟨h80,short_80⟩
  have h82 : shortPrefix 82=true := Bool.and_eq_true_iff.mpr ⟨h81,short_81⟩
  have h83 : shortPrefix 83=true := Bool.and_eq_true_iff.mpr ⟨h82,short_82⟩
  have h84 : shortPrefix 84=true := Bool.and_eq_true_iff.mpr ⟨h83,short_83⟩
  have h85 : shortPrefix 85=true := Bool.and_eq_true_iff.mpr ⟨h84,short_84⟩
  have h86 : shortPrefix 86=true := Bool.and_eq_true_iff.mpr ⟨h85,short_85⟩
  have h87 : shortPrefix 87=true := Bool.and_eq_true_iff.mpr ⟨h86,short_86⟩
  have h88 : shortPrefix 88=true := Bool.and_eq_true_iff.mpr ⟨h87,short_87⟩
  have h89 : shortPrefix 89=true := Bool.and_eq_true_iff.mpr ⟨h88,short_88⟩
  have h90 : shortPrefix 90=true := Bool.and_eq_true_iff.mpr ⟨h89,short_89⟩
  have h91 : shortPrefix 91=true := Bool.and_eq_true_iff.mpr ⟨h90,short_90⟩
  have h92 : shortPrefix 92=true := Bool.and_eq_true_iff.mpr ⟨h91,short_91⟩
  have h93 : shortPrefix 93=true := Bool.and_eq_true_iff.mpr ⟨h92,short_92⟩
  have h94 : shortPrefix 94=true := Bool.and_eq_true_iff.mpr ⟨h93,short_93⟩
  have h95 : shortPrefix 95=true := Bool.and_eq_true_iff.mpr ⟨h94,short_94⟩
  have h96 : shortPrefix 96=true := Bool.and_eq_true_iff.mpr ⟨h95,short_95⟩
  have h97 : shortPrefix 97=true := Bool.and_eq_true_iff.mpr ⟨h96,short_96⟩
  have h98 : shortPrefix 98=true := Bool.and_eq_true_iff.mpr ⟨h97,short_97⟩
  have h99 : shortPrefix 99=true := Bool.and_eq_true_iff.mpr ⟨h98,short_98⟩
  have h100 : shortPrefix 100=true := Bool.and_eq_true_iff.mpr ⟨h99,short_99⟩
  have h101 : shortPrefix 101=true := Bool.and_eq_true_iff.mpr ⟨h100,short_100⟩
  have h102 : shortPrefix 102=true := Bool.and_eq_true_iff.mpr ⟨h101,short_101⟩
  have h103 : shortPrefix 103=true := Bool.and_eq_true_iff.mpr ⟨h102,short_102⟩
  have h104 : shortPrefix 104=true := Bool.and_eq_true_iff.mpr ⟨h103,short_103⟩
  have h105 : shortPrefix 105=true := Bool.and_eq_true_iff.mpr ⟨h104,short_104⟩
  have h106 : shortPrefix 106=true := Bool.and_eq_true_iff.mpr ⟨h105,short_105⟩
  have h107 : shortPrefix 107=true := Bool.and_eq_true_iff.mpr ⟨h106,short_106⟩
  have h108 : shortPrefix 108=true := Bool.and_eq_true_iff.mpr ⟨h107,short_107⟩
  have h109 : shortPrefix 109=true := Bool.and_eq_true_iff.mpr ⟨h108,short_108⟩
  have h110 : shortPrefix 110=true := Bool.and_eq_true_iff.mpr ⟨h109,short_109⟩
  have h111 : shortPrefix 111=true := Bool.and_eq_true_iff.mpr ⟨h110,short_110⟩
  have h112 : shortPrefix 112=true := Bool.and_eq_true_iff.mpr ⟨h111,short_111⟩
  have h113 : shortPrefix 113=true := Bool.and_eq_true_iff.mpr ⟨h112,short_112⟩
  have h114 : shortPrefix 114=true := Bool.and_eq_true_iff.mpr ⟨h113,short_113⟩
  have h115 : shortPrefix 115=true := Bool.and_eq_true_iff.mpr ⟨h114,short_114⟩
  have h116 : shortPrefix 116=true := Bool.and_eq_true_iff.mpr ⟨h115,short_115⟩
  have h117 : shortPrefix 117=true := Bool.and_eq_true_iff.mpr ⟨h116,short_116⟩
  have h118 : shortPrefix 118=true := Bool.and_eq_true_iff.mpr ⟨h117,short_117⟩
  have h119 : shortPrefix 119=true := Bool.and_eq_true_iff.mpr ⟨h118,short_118⟩
  have h120 : shortPrefix 120=true := Bool.and_eq_true_iff.mpr ⟨h119,short_119⟩
  have h121 : shortPrefix 121=true := Bool.and_eq_true_iff.mpr ⟨h120,short_120⟩
  have h122 : shortPrefix 122=true := Bool.and_eq_true_iff.mpr ⟨h121,short_121⟩
  have h123 : shortPrefix 123=true := Bool.and_eq_true_iff.mpr ⟨h122,short_122⟩
  have h124 : shortPrefix 124=true := Bool.and_eq_true_iff.mpr ⟨h123,short_123⟩
  have h125 : shortPrefix 125=true := Bool.and_eq_true_iff.mpr ⟨h124,short_124⟩
  have h126 : shortPrefix 126=true := Bool.and_eq_true_iff.mpr ⟨h125,short_125⟩
  have h127 : shortPrefix 127=true := Bool.and_eq_true_iff.mpr ⟨h126,short_126⟩
  have h128 : shortPrefix 128=true := Bool.and_eq_true_iff.mpr ⟨h127,short_127⟩
  have h129 : shortPrefix 129=true := Bool.and_eq_true_iff.mpr ⟨h128,short_128⟩
  have h130 : shortPrefix 130=true := Bool.and_eq_true_iff.mpr ⟨h129,short_129⟩
  have h131 : shortPrefix 131=true := Bool.and_eq_true_iff.mpr ⟨h130,short_130⟩
  have h132 : shortPrefix 132=true := Bool.and_eq_true_iff.mpr ⟨h131,short_131⟩
  have h133 : shortPrefix 133=true := Bool.and_eq_true_iff.mpr ⟨h132,short_132⟩
  have h134 : shortPrefix 134=true := Bool.and_eq_true_iff.mpr ⟨h133,short_133⟩
  have h135 : shortPrefix 135=true := Bool.and_eq_true_iff.mpr ⟨h134,short_134⟩
  have h136 : shortPrefix 136=true := Bool.and_eq_true_iff.mpr ⟨h135,short_135⟩
  have h137 : shortPrefix 137=true := Bool.and_eq_true_iff.mpr ⟨h136,short_136⟩
  have h138 : shortPrefix 138=true := Bool.and_eq_true_iff.mpr ⟨h137,short_137⟩
  have h139 : shortPrefix 139=true := Bool.and_eq_true_iff.mpr ⟨h138,short_138⟩
  have h140 : shortPrefix 140=true := Bool.and_eq_true_iff.mpr ⟨h139,short_139⟩
  have h141 : shortPrefix 141=true := Bool.and_eq_true_iff.mpr ⟨h140,short_140⟩
  have h142 : shortPrefix 142=true := Bool.and_eq_true_iff.mpr ⟨h141,short_141⟩
  have h143 : shortPrefix 143=true := Bool.and_eq_true_iff.mpr ⟨h142,short_142⟩
  have h144 : shortPrefix 144=true := Bool.and_eq_true_iff.mpr ⟨h143,short_143⟩
  have h145 : shortPrefix 145=true := Bool.and_eq_true_iff.mpr ⟨h144,short_144⟩
  have h146 : shortPrefix 146=true := Bool.and_eq_true_iff.mpr ⟨h145,short_145⟩
  have h147 : shortPrefix 147=true := Bool.and_eq_true_iff.mpr ⟨h146,short_146⟩
  have h148 : shortPrefix 148=true := Bool.and_eq_true_iff.mpr ⟨h147,short_147⟩
  have h149 : shortPrefix 149=true := Bool.and_eq_true_iff.mpr ⟨h148,short_148⟩
  have h150 : shortPrefix 150=true := Bool.and_eq_true_iff.mpr ⟨h149,short_149⟩
  have h151 : shortPrefix 151=true := Bool.and_eq_true_iff.mpr ⟨h150,short_150⟩
  have h152 : shortPrefix 152=true := Bool.and_eq_true_iff.mpr ⟨h151,short_151⟩
  have h153 : shortPrefix 153=true := Bool.and_eq_true_iff.mpr ⟨h152,short_152⟩
  have h154 : shortPrefix 154=true := Bool.and_eq_true_iff.mpr ⟨h153,short_153⟩
  have h155 : shortPrefix 155=true := Bool.and_eq_true_iff.mpr ⟨h154,short_154⟩
  have h156 : shortPrefix 156=true := Bool.and_eq_true_iff.mpr ⟨h155,short_155⟩
  have h157 : shortPrefix 157=true := Bool.and_eq_true_iff.mpr ⟨h156,short_156⟩
  have h158 : shortPrefix 158=true := Bool.and_eq_true_iff.mpr ⟨h157,short_157⟩
  have h159 : shortPrefix 159=true := Bool.and_eq_true_iff.mpr ⟨h158,short_158⟩
  have h160 : shortPrefix 160=true := Bool.and_eq_true_iff.mpr ⟨h159,short_159⟩
  have h161 : shortPrefix 161=true := Bool.and_eq_true_iff.mpr ⟨h160,short_160⟩
  have h162 : shortPrefix 162=true := Bool.and_eq_true_iff.mpr ⟨h161,short_161⟩
  have h163 : shortPrefix 163=true := Bool.and_eq_true_iff.mpr ⟨h162,short_162⟩
  have h164 : shortPrefix 164=true := Bool.and_eq_true_iff.mpr ⟨h163,short_163⟩
  have h165 : shortPrefix 165=true := Bool.and_eq_true_iff.mpr ⟨h164,short_164⟩
  have h166 : shortPrefix 166=true := Bool.and_eq_true_iff.mpr ⟨h165,short_165⟩
  have h167 : shortPrefix 167=true := Bool.and_eq_true_iff.mpr ⟨h166,short_166⟩
  have h168 : shortPrefix 168=true := Bool.and_eq_true_iff.mpr ⟨h167,short_167⟩
  have h169 : shortPrefix 169=true := Bool.and_eq_true_iff.mpr ⟨h168,short_168⟩
  have h170 : shortPrefix 170=true := Bool.and_eq_true_iff.mpr ⟨h169,short_169⟩
  have h171 : shortPrefix 171=true := Bool.and_eq_true_iff.mpr ⟨h170,short_170⟩
  have h172 : shortPrefix 172=true := Bool.and_eq_true_iff.mpr ⟨h171,short_171⟩
  have h173 : shortPrefix 173=true := Bool.and_eq_true_iff.mpr ⟨h172,short_172⟩
  have h174 : shortPrefix 174=true := Bool.and_eq_true_iff.mpr ⟨h173,short_173⟩
  have h175 : shortPrefix 175=true := Bool.and_eq_true_iff.mpr ⟨h174,short_174⟩
  have h176 : shortPrefix 176=true := Bool.and_eq_true_iff.mpr ⟨h175,short_175⟩
  have h177 : shortPrefix 177=true := Bool.and_eq_true_iff.mpr ⟨h176,short_176⟩
  have h178 : shortPrefix 178=true := Bool.and_eq_true_iff.mpr ⟨h177,short_177⟩
  have h179 : shortPrefix 179=true := Bool.and_eq_true_iff.mpr ⟨h178,short_178⟩
  have h180 : shortPrefix 180=true := Bool.and_eq_true_iff.mpr ⟨h179,short_179⟩
  have h181 : shortPrefix 181=true := Bool.and_eq_true_iff.mpr ⟨h180,short_180⟩
  have h182 : shortPrefix 182=true := Bool.and_eq_true_iff.mpr ⟨h181,short_181⟩
  have h183 : shortPrefix 183=true := Bool.and_eq_true_iff.mpr ⟨h182,short_182⟩
  have h184 : shortPrefix 184=true := Bool.and_eq_true_iff.mpr ⟨h183,short_183⟩
  have h185 : shortPrefix 185=true := Bool.and_eq_true_iff.mpr ⟨h184,short_184⟩
  have h186 : shortPrefix 186=true := Bool.and_eq_true_iff.mpr ⟨h185,short_185⟩
  have h187 : shortPrefix 187=true := Bool.and_eq_true_iff.mpr ⟨h186,short_186⟩
  have h188 : shortPrefix 188=true := Bool.and_eq_true_iff.mpr ⟨h187,short_187⟩
  have h189 : shortPrefix 189=true := Bool.and_eq_true_iff.mpr ⟨h188,short_188⟩
  have h190 : shortPrefix 190=true := Bool.and_eq_true_iff.mpr ⟨h189,short_189⟩
  have h191 : shortPrefix 191=true := Bool.and_eq_true_iff.mpr ⟨h190,short_190⟩
  have h192 : shortPrefix 192=true := Bool.and_eq_true_iff.mpr ⟨h191,short_191⟩
  have h193 : shortPrefix 193=true := Bool.and_eq_true_iff.mpr ⟨h192,short_192⟩
  have h194 : shortPrefix 194=true := Bool.and_eq_true_iff.mpr ⟨h193,short_193⟩
  exact h194

theorem finite_edge {i q n near far : Nat} (iv : i<194) (qv : q<4) (lo : 30≤n) (hi : n<41)
    (left : near∈fronts i (n-15)) (rightSide : far∈fronts (double q) 13)
    (joined : far∈PentominoOrdinaryFrontier.farCandidates 5 near) :
    (flag i (n%6)).testBit q=true := by
  have rr := short_member short_all iv
  have atN := List.all_eq_true.mp rr (n-30) (List.mem_range.mpr (by omega))
  have eq : 30+(n-30)=n := by omega
  rw [eq] at atN
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp atN near left) far joined)
    q (List.mem_range.mpr qv)
  have hit : (right q).contains far=true := by simpa using right_member qv rightSide
  simpa [hit] using h

end PentominoShallowDiagonal
#print axioms PentominoShallowDiagonal.finite_edge
