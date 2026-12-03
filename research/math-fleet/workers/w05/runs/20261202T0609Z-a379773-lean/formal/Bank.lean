import BankRows00
import BankRows01
import BankRows02
import BankRows03
import BankRows04
import BankRows05
import BankRows06
import BankRows07
import BankRows08
import BankRows09
import BankRows10
import BankRows11
import BankRows12

/-! Exact cached witness values and scores. All row claims are checked by the Lean kernel. -/
namespace A379773.FiniteBank

def tree0 : Tree := .node row0 Tree.empty Tree.empty
theorem tree0_valid : tree0.Valid := ⟨row0_valid, True.intro, True.intro⟩

def tree1 : Tree := .node row1 tree0 Tree.empty
theorem tree1_valid : tree1.Valid := ⟨row1_valid, tree0_valid, True.intro⟩

def tree3 : Tree := .node row3 Tree.empty Tree.empty
theorem tree3_valid : tree3.Valid := ⟨row3_valid, True.intro, True.intro⟩

def tree2 : Tree := .node row2 tree1 tree3
theorem tree2_valid : tree2.Valid := ⟨row2_valid, tree1_valid, tree3_valid⟩

def tree5 : Tree := .node row5 Tree.empty Tree.empty
theorem tree5_valid : tree5.Valid := ⟨row5_valid, True.intro, True.intro⟩

def tree6 : Tree := .node row6 tree5 Tree.empty
theorem tree6_valid : tree6.Valid := ⟨row6_valid, tree5_valid, True.intro⟩

def tree8 : Tree := .node row8 Tree.empty Tree.empty
theorem tree8_valid : tree8.Valid := ⟨row8_valid, True.intro, True.intro⟩

def tree7 : Tree := .node row7 tree6 tree8
theorem tree7_valid : tree7.Valid := ⟨row7_valid, tree6_valid, tree8_valid⟩

def tree4 : Tree := .node row4 tree2 tree7
theorem tree4_valid : tree4.Valid := ⟨row4_valid, tree2_valid, tree7_valid⟩

def tree10 : Tree := .node row10 Tree.empty Tree.empty
theorem tree10_valid : tree10.Valid := ⟨row10_valid, True.intro, True.intro⟩

def tree11 : Tree := .node row11 tree10 Tree.empty
theorem tree11_valid : tree11.Valid := ⟨row11_valid, tree10_valid, True.intro⟩

def tree13 : Tree := .node row13 Tree.empty Tree.empty
theorem tree13_valid : tree13.Valid := ⟨row13_valid, True.intro, True.intro⟩

def tree12 : Tree := .node row12 tree11 tree13
theorem tree12_valid : tree12.Valid := ⟨row12_valid, tree11_valid, tree13_valid⟩

def tree15 : Tree := .node row15 Tree.empty Tree.empty
theorem tree15_valid : tree15.Valid := ⟨row15_valid, True.intro, True.intro⟩

def tree17 : Tree := .node row17 Tree.empty Tree.empty
theorem tree17_valid : tree17.Valid := ⟨row17_valid, True.intro, True.intro⟩

def tree16 : Tree := .node row16 tree15 tree17
theorem tree16_valid : tree16.Valid := ⟨row16_valid, tree15_valid, tree17_valid⟩

def tree14 : Tree := .node row14 tree12 tree16
theorem tree14_valid : tree14.Valid := ⟨row14_valid, tree12_valid, tree16_valid⟩

def tree9 : Tree := .node row9 tree4 tree14
theorem tree9_valid : tree9.Valid := ⟨row9_valid, tree4_valid, tree14_valid⟩

def tree19 : Tree := .node row19 Tree.empty Tree.empty
theorem tree19_valid : tree19.Valid := ⟨row19_valid, True.intro, True.intro⟩

def tree20 : Tree := .node row20 tree19 Tree.empty
theorem tree20_valid : tree20.Valid := ⟨row20_valid, tree19_valid, True.intro⟩

def tree22 : Tree := .node row22 Tree.empty Tree.empty
theorem tree22_valid : tree22.Valid := ⟨row22_valid, True.intro, True.intro⟩

def tree21 : Tree := .node row21 tree20 tree22
theorem tree21_valid : tree21.Valid := ⟨row21_valid, tree20_valid, tree22_valid⟩

def tree24 : Tree := .node row24 Tree.empty Tree.empty
theorem tree24_valid : tree24.Valid := ⟨row24_valid, True.intro, True.intro⟩

def tree25 : Tree := .node row25 tree24 Tree.empty
theorem tree25_valid : tree25.Valid := ⟨row25_valid, tree24_valid, True.intro⟩

def tree27 : Tree := .node row27 Tree.empty Tree.empty
theorem tree27_valid : tree27.Valid := ⟨row27_valid, True.intro, True.intro⟩

def tree26 : Tree := .node row26 tree25 tree27
theorem tree26_valid : tree26.Valid := ⟨row26_valid, tree25_valid, tree27_valid⟩

def tree23 : Tree := .node row23 tree21 tree26
theorem tree23_valid : tree23.Valid := ⟨row23_valid, tree21_valid, tree26_valid⟩

def tree29 : Tree := .node row29 Tree.empty Tree.empty
theorem tree29_valid : tree29.Valid := ⟨row29_valid, True.intro, True.intro⟩

def tree30 : Tree := .node row30 tree29 Tree.empty
theorem tree30_valid : tree30.Valid := ⟨row30_valid, tree29_valid, True.intro⟩

def tree32 : Tree := .node row32 Tree.empty Tree.empty
theorem tree32_valid : tree32.Valid := ⟨row32_valid, True.intro, True.intro⟩

def tree31 : Tree := .node row31 tree30 tree32
theorem tree31_valid : tree31.Valid := ⟨row31_valid, tree30_valid, tree32_valid⟩

def tree34 : Tree := .node row34 Tree.empty Tree.empty
theorem tree34_valid : tree34.Valid := ⟨row34_valid, True.intro, True.intro⟩

def tree36 : Tree := .node row36 Tree.empty Tree.empty
theorem tree36_valid : tree36.Valid := ⟨row36_valid, True.intro, True.intro⟩

def tree35 : Tree := .node row35 tree34 tree36
theorem tree35_valid : tree35.Valid := ⟨row35_valid, tree34_valid, tree36_valid⟩

def tree33 : Tree := .node row33 tree31 tree35
theorem tree33_valid : tree33.Valid := ⟨row33_valid, tree31_valid, tree35_valid⟩

def tree28 : Tree := .node row28 tree23 tree33
theorem tree28_valid : tree28.Valid := ⟨row28_valid, tree23_valid, tree33_valid⟩

def tree18 : Tree := .node row18 tree9 tree28
theorem tree18_valid : tree18.Valid := ⟨row18_valid, tree9_valid, tree28_valid⟩

def tree38 : Tree := .node row38 Tree.empty Tree.empty
theorem tree38_valid : tree38.Valid := ⟨row38_valid, True.intro, True.intro⟩

def tree39 : Tree := .node row39 tree38 Tree.empty
theorem tree39_valid : tree39.Valid := ⟨row39_valid, tree38_valid, True.intro⟩

def tree41 : Tree := .node row41 Tree.empty Tree.empty
theorem tree41_valid : tree41.Valid := ⟨row41_valid, True.intro, True.intro⟩

def tree40 : Tree := .node row40 tree39 tree41
theorem tree40_valid : tree40.Valid := ⟨row40_valid, tree39_valid, tree41_valid⟩

def tree43 : Tree := .node row43 Tree.empty Tree.empty
theorem tree43_valid : tree43.Valid := ⟨row43_valid, True.intro, True.intro⟩

def tree44 : Tree := .node row44 tree43 Tree.empty
theorem tree44_valid : tree44.Valid := ⟨row44_valid, tree43_valid, True.intro⟩

def tree46 : Tree := .node row46 Tree.empty Tree.empty
theorem tree46_valid : tree46.Valid := ⟨row46_valid, True.intro, True.intro⟩

def tree45 : Tree := .node row45 tree44 tree46
theorem tree45_valid : tree45.Valid := ⟨row45_valid, tree44_valid, tree46_valid⟩

def tree42 : Tree := .node row42 tree40 tree45
theorem tree42_valid : tree42.Valid := ⟨row42_valid, tree40_valid, tree45_valid⟩

def tree48 : Tree := .node row48 Tree.empty Tree.empty
theorem tree48_valid : tree48.Valid := ⟨row48_valid, True.intro, True.intro⟩

def tree49 : Tree := .node row49 tree48 Tree.empty
theorem tree49_valid : tree49.Valid := ⟨row49_valid, tree48_valid, True.intro⟩

def tree51 : Tree := .node row51 Tree.empty Tree.empty
theorem tree51_valid : tree51.Valid := ⟨row51_valid, True.intro, True.intro⟩

def tree50 : Tree := .node row50 tree49 tree51
theorem tree50_valid : tree50.Valid := ⟨row50_valid, tree49_valid, tree51_valid⟩

def tree53 : Tree := .node row53 Tree.empty Tree.empty
theorem tree53_valid : tree53.Valid := ⟨row53_valid, True.intro, True.intro⟩

def tree55 : Tree := .node row55 Tree.empty Tree.empty
theorem tree55_valid : tree55.Valid := ⟨row55_valid, True.intro, True.intro⟩

def tree54 : Tree := .node row54 tree53 tree55
theorem tree54_valid : tree54.Valid := ⟨row54_valid, tree53_valid, tree55_valid⟩

def tree52 : Tree := .node row52 tree50 tree54
theorem tree52_valid : tree52.Valid := ⟨row52_valid, tree50_valid, tree54_valid⟩

def tree47 : Tree := .node row47 tree42 tree52
theorem tree47_valid : tree47.Valid := ⟨row47_valid, tree42_valid, tree52_valid⟩

def tree57 : Tree := .node row57 Tree.empty Tree.empty
theorem tree57_valid : tree57.Valid := ⟨row57_valid, True.intro, True.intro⟩

def tree58 : Tree := .node row58 tree57 Tree.empty
theorem tree58_valid : tree58.Valid := ⟨row58_valid, tree57_valid, True.intro⟩

def tree60 : Tree := .node row60 Tree.empty Tree.empty
theorem tree60_valid : tree60.Valid := ⟨row60_valid, True.intro, True.intro⟩

def tree59 : Tree := .node row59 tree58 tree60
theorem tree59_valid : tree59.Valid := ⟨row59_valid, tree58_valid, tree60_valid⟩

def tree62 : Tree := .node row62 Tree.empty Tree.empty
theorem tree62_valid : tree62.Valid := ⟨row62_valid, True.intro, True.intro⟩

def tree64 : Tree := .node row64 Tree.empty Tree.empty
theorem tree64_valid : tree64.Valid := ⟨row64_valid, True.intro, True.intro⟩

def tree63 : Tree := .node row63 tree62 tree64
theorem tree63_valid : tree63.Valid := ⟨row63_valid, tree62_valid, tree64_valid⟩

def tree61 : Tree := .node row61 tree59 tree63
theorem tree61_valid : tree61.Valid := ⟨row61_valid, tree59_valid, tree63_valid⟩

def tree66 : Tree := .node row66 Tree.empty Tree.empty
theorem tree66_valid : tree66.Valid := ⟨row66_valid, True.intro, True.intro⟩

def tree67 : Tree := .node row67 tree66 Tree.empty
theorem tree67_valid : tree67.Valid := ⟨row67_valid, tree66_valid, True.intro⟩

def tree69 : Tree := .node row69 Tree.empty Tree.empty
theorem tree69_valid : tree69.Valid := ⟨row69_valid, True.intro, True.intro⟩

def tree68 : Tree := .node row68 tree67 tree69
theorem tree68_valid : tree68.Valid := ⟨row68_valid, tree67_valid, tree69_valid⟩

def tree71 : Tree := .node row71 Tree.empty Tree.empty
theorem tree71_valid : tree71.Valid := ⟨row71_valid, True.intro, True.intro⟩

def tree73 : Tree := .node row73 Tree.empty Tree.empty
theorem tree73_valid : tree73.Valid := ⟨row73_valid, True.intro, True.intro⟩

def tree72 : Tree := .node row72 tree71 tree73
theorem tree72_valid : tree72.Valid := ⟨row72_valid, tree71_valid, tree73_valid⟩

def tree70 : Tree := .node row70 tree68 tree72
theorem tree70_valid : tree70.Valid := ⟨row70_valid, tree68_valid, tree72_valid⟩

def tree65 : Tree := .node row65 tree61 tree70
theorem tree65_valid : tree65.Valid := ⟨row65_valid, tree61_valid, tree70_valid⟩

def tree56 : Tree := .node row56 tree47 tree65
theorem tree56_valid : tree56.Valid := ⟨row56_valid, tree47_valid, tree65_valid⟩

def tree37 : Tree := .node row37 tree18 tree56
theorem tree37_valid : tree37.Valid := ⟨row37_valid, tree18_valid, tree56_valid⟩

def tree75 : Tree := .node row75 Tree.empty Tree.empty
theorem tree75_valid : tree75.Valid := ⟨row75_valid, True.intro, True.intro⟩

def tree76 : Tree := .node row76 tree75 Tree.empty
theorem tree76_valid : tree76.Valid := ⟨row76_valid, tree75_valid, True.intro⟩

def tree78 : Tree := .node row78 Tree.empty Tree.empty
theorem tree78_valid : tree78.Valid := ⟨row78_valid, True.intro, True.intro⟩

def tree77 : Tree := .node row77 tree76 tree78
theorem tree77_valid : tree77.Valid := ⟨row77_valid, tree76_valid, tree78_valid⟩

def tree80 : Tree := .node row80 Tree.empty Tree.empty
theorem tree80_valid : tree80.Valid := ⟨row80_valid, True.intro, True.intro⟩

def tree81 : Tree := .node row81 tree80 Tree.empty
theorem tree81_valid : tree81.Valid := ⟨row81_valid, tree80_valid, True.intro⟩

def tree83 : Tree := .node row83 Tree.empty Tree.empty
theorem tree83_valid : tree83.Valid := ⟨row83_valid, True.intro, True.intro⟩

def tree82 : Tree := .node row82 tree81 tree83
theorem tree82_valid : tree82.Valid := ⟨row82_valid, tree81_valid, tree83_valid⟩

def tree79 : Tree := .node row79 tree77 tree82
theorem tree79_valid : tree79.Valid := ⟨row79_valid, tree77_valid, tree82_valid⟩

def tree85 : Tree := .node row85 Tree.empty Tree.empty
theorem tree85_valid : tree85.Valid := ⟨row85_valid, True.intro, True.intro⟩

def tree86 : Tree := .node row86 tree85 Tree.empty
theorem tree86_valid : tree86.Valid := ⟨row86_valid, tree85_valid, True.intro⟩

def tree88 : Tree := .node row88 Tree.empty Tree.empty
theorem tree88_valid : tree88.Valid := ⟨row88_valid, True.intro, True.intro⟩

def tree87 : Tree := .node row87 tree86 tree88
theorem tree87_valid : tree87.Valid := ⟨row87_valid, tree86_valid, tree88_valid⟩

def tree90 : Tree := .node row90 Tree.empty Tree.empty
theorem tree90_valid : tree90.Valid := ⟨row90_valid, True.intro, True.intro⟩

def tree92 : Tree := .node row92 Tree.empty Tree.empty
theorem tree92_valid : tree92.Valid := ⟨row92_valid, True.intro, True.intro⟩

def tree91 : Tree := .node row91 tree90 tree92
theorem tree91_valid : tree91.Valid := ⟨row91_valid, tree90_valid, tree92_valid⟩

def tree89 : Tree := .node row89 tree87 tree91
theorem tree89_valid : tree89.Valid := ⟨row89_valid, tree87_valid, tree91_valid⟩

def tree84 : Tree := .node row84 tree79 tree89
theorem tree84_valid : tree84.Valid := ⟨row84_valid, tree79_valid, tree89_valid⟩

def tree94 : Tree := .node row94 Tree.empty Tree.empty
theorem tree94_valid : tree94.Valid := ⟨row94_valid, True.intro, True.intro⟩

def tree95 : Tree := .node row95 tree94 Tree.empty
theorem tree95_valid : tree95.Valid := ⟨row95_valid, tree94_valid, True.intro⟩

def tree97 : Tree := .node row97 Tree.empty Tree.empty
theorem tree97_valid : tree97.Valid := ⟨row97_valid, True.intro, True.intro⟩

def tree96 : Tree := .node row96 tree95 tree97
theorem tree96_valid : tree96.Valid := ⟨row96_valid, tree95_valid, tree97_valid⟩

def tree99 : Tree := .node row99 Tree.empty Tree.empty
theorem tree99_valid : tree99.Valid := ⟨row99_valid, True.intro, True.intro⟩

def tree100 : Tree := .node row100 tree99 Tree.empty
theorem tree100_valid : tree100.Valid := ⟨row100_valid, tree99_valid, True.intro⟩

def tree102 : Tree := .node row102 Tree.empty Tree.empty
theorem tree102_valid : tree102.Valid := ⟨row102_valid, True.intro, True.intro⟩

def tree101 : Tree := .node row101 tree100 tree102
theorem tree101_valid : tree101.Valid := ⟨row101_valid, tree100_valid, tree102_valid⟩

def tree98 : Tree := .node row98 tree96 tree101
theorem tree98_valid : tree98.Valid := ⟨row98_valid, tree96_valid, tree101_valid⟩

def tree104 : Tree := .node row104 Tree.empty Tree.empty
theorem tree104_valid : tree104.Valid := ⟨row104_valid, True.intro, True.intro⟩

def tree105 : Tree := .node row105 tree104 Tree.empty
theorem tree105_valid : tree105.Valid := ⟨row105_valid, tree104_valid, True.intro⟩

def tree107 : Tree := .node row107 Tree.empty Tree.empty
theorem tree107_valid : tree107.Valid := ⟨row107_valid, True.intro, True.intro⟩

def tree106 : Tree := .node row106 tree105 tree107
theorem tree106_valid : tree106.Valid := ⟨row106_valid, tree105_valid, tree107_valid⟩

def tree109 : Tree := .node row109 Tree.empty Tree.empty
theorem tree109_valid : tree109.Valid := ⟨row109_valid, True.intro, True.intro⟩

def tree111 : Tree := .node row111 Tree.empty Tree.empty
theorem tree111_valid : tree111.Valid := ⟨row111_valid, True.intro, True.intro⟩

def tree110 : Tree := .node row110 tree109 tree111
theorem tree110_valid : tree110.Valid := ⟨row110_valid, tree109_valid, tree111_valid⟩

def tree108 : Tree := .node row108 tree106 tree110
theorem tree108_valid : tree108.Valid := ⟨row108_valid, tree106_valid, tree110_valid⟩

def tree103 : Tree := .node row103 tree98 tree108
theorem tree103_valid : tree103.Valid := ⟨row103_valid, tree98_valid, tree108_valid⟩

def tree93 : Tree := .node row93 tree84 tree103
theorem tree93_valid : tree93.Valid := ⟨row93_valid, tree84_valid, tree103_valid⟩

def tree113 : Tree := .node row113 Tree.empty Tree.empty
theorem tree113_valid : tree113.Valid := ⟨row113_valid, True.intro, True.intro⟩

def tree114 : Tree := .node row114 tree113 Tree.empty
theorem tree114_valid : tree114.Valid := ⟨row114_valid, tree113_valid, True.intro⟩

def tree116 : Tree := .node row116 Tree.empty Tree.empty
theorem tree116_valid : tree116.Valid := ⟨row116_valid, True.intro, True.intro⟩

def tree115 : Tree := .node row115 tree114 tree116
theorem tree115_valid : tree115.Valid := ⟨row115_valid, tree114_valid, tree116_valid⟩

def tree118 : Tree := .node row118 Tree.empty Tree.empty
theorem tree118_valid : tree118.Valid := ⟨row118_valid, True.intro, True.intro⟩

def tree119 : Tree := .node row119 tree118 Tree.empty
theorem tree119_valid : tree119.Valid := ⟨row119_valid, tree118_valid, True.intro⟩

def tree121 : Tree := .node row121 Tree.empty Tree.empty
theorem tree121_valid : tree121.Valid := ⟨row121_valid, True.intro, True.intro⟩

def tree120 : Tree := .node row120 tree119 tree121
theorem tree120_valid : tree120.Valid := ⟨row120_valid, tree119_valid, tree121_valid⟩

def tree117 : Tree := .node row117 tree115 tree120
theorem tree117_valid : tree117.Valid := ⟨row117_valid, tree115_valid, tree120_valid⟩

def tree123 : Tree := .node row123 Tree.empty Tree.empty
theorem tree123_valid : tree123.Valid := ⟨row123_valid, True.intro, True.intro⟩

def tree124 : Tree := .node row124 tree123 Tree.empty
theorem tree124_valid : tree124.Valid := ⟨row124_valid, tree123_valid, True.intro⟩

def tree126 : Tree := .node row126 Tree.empty Tree.empty
theorem tree126_valid : tree126.Valid := ⟨row126_valid, True.intro, True.intro⟩

def tree125 : Tree := .node row125 tree124 tree126
theorem tree125_valid : tree125.Valid := ⟨row125_valid, tree124_valid, tree126_valid⟩

def tree128 : Tree := .node row128 Tree.empty Tree.empty
theorem tree128_valid : tree128.Valid := ⟨row128_valid, True.intro, True.intro⟩

def tree130 : Tree := .node row130 Tree.empty Tree.empty
theorem tree130_valid : tree130.Valid := ⟨row130_valid, True.intro, True.intro⟩

def tree129 : Tree := .node row129 tree128 tree130
theorem tree129_valid : tree129.Valid := ⟨row129_valid, tree128_valid, tree130_valid⟩

def tree127 : Tree := .node row127 tree125 tree129
theorem tree127_valid : tree127.Valid := ⟨row127_valid, tree125_valid, tree129_valid⟩

def tree122 : Tree := .node row122 tree117 tree127
theorem tree122_valid : tree122.Valid := ⟨row122_valid, tree117_valid, tree127_valid⟩

def tree132 : Tree := .node row132 Tree.empty Tree.empty
theorem tree132_valid : tree132.Valid := ⟨row132_valid, True.intro, True.intro⟩

def tree133 : Tree := .node row133 tree132 Tree.empty
theorem tree133_valid : tree133.Valid := ⟨row133_valid, tree132_valid, True.intro⟩

def tree135 : Tree := .node row135 Tree.empty Tree.empty
theorem tree135_valid : tree135.Valid := ⟨row135_valid, True.intro, True.intro⟩

def tree134 : Tree := .node row134 tree133 tree135
theorem tree134_valid : tree134.Valid := ⟨row134_valid, tree133_valid, tree135_valid⟩

def tree137 : Tree := .node row137 Tree.empty Tree.empty
theorem tree137_valid : tree137.Valid := ⟨row137_valid, True.intro, True.intro⟩

def tree139 : Tree := .node row139 Tree.empty Tree.empty
theorem tree139_valid : tree139.Valid := ⟨row139_valid, True.intro, True.intro⟩

def tree138 : Tree := .node row138 tree137 tree139
theorem tree138_valid : tree138.Valid := ⟨row138_valid, tree137_valid, tree139_valid⟩

def tree136 : Tree := .node row136 tree134 tree138
theorem tree136_valid : tree136.Valid := ⟨row136_valid, tree134_valid, tree138_valid⟩

def tree141 : Tree := .node row141 Tree.empty Tree.empty
theorem tree141_valid : tree141.Valid := ⟨row141_valid, True.intro, True.intro⟩

def tree142 : Tree := .node row142 tree141 Tree.empty
theorem tree142_valid : tree142.Valid := ⟨row142_valid, tree141_valid, True.intro⟩

def tree144 : Tree := .node row144 Tree.empty Tree.empty
theorem tree144_valid : tree144.Valid := ⟨row144_valid, True.intro, True.intro⟩

def tree143 : Tree := .node row143 tree142 tree144
theorem tree143_valid : tree143.Valid := ⟨row143_valid, tree142_valid, tree144_valid⟩

def tree146 : Tree := .node row146 Tree.empty Tree.empty
theorem tree146_valid : tree146.Valid := ⟨row146_valid, True.intro, True.intro⟩

def tree148 : Tree := .node row148 Tree.empty Tree.empty
theorem tree148_valid : tree148.Valid := ⟨row148_valid, True.intro, True.intro⟩

def tree147 : Tree := .node row147 tree146 tree148
theorem tree147_valid : tree147.Valid := ⟨row147_valid, tree146_valid, tree148_valid⟩

def tree145 : Tree := .node row145 tree143 tree147
theorem tree145_valid : tree145.Valid := ⟨row145_valid, tree143_valid, tree147_valid⟩

def tree140 : Tree := .node row140 tree136 tree145
theorem tree140_valid : tree140.Valid := ⟨row140_valid, tree136_valid, tree145_valid⟩

def tree131 : Tree := .node row131 tree122 tree140
theorem tree131_valid : tree131.Valid := ⟨row131_valid, tree122_valid, tree140_valid⟩

def tree112 : Tree := .node row112 tree93 tree131
theorem tree112_valid : tree112.Valid := ⟨row112_valid, tree93_valid, tree131_valid⟩

def tree74 : Tree := .node row74 tree37 tree112
theorem tree74_valid : tree74.Valid := ⟨row74_valid, tree37_valid, tree112_valid⟩

def tree150 : Tree := .node row150 Tree.empty Tree.empty
theorem tree150_valid : tree150.Valid := ⟨row150_valid, True.intro, True.intro⟩

def tree151 : Tree := .node row151 tree150 Tree.empty
theorem tree151_valid : tree151.Valid := ⟨row151_valid, tree150_valid, True.intro⟩

def tree153 : Tree := .node row153 Tree.empty Tree.empty
theorem tree153_valid : tree153.Valid := ⟨row153_valid, True.intro, True.intro⟩

def tree152 : Tree := .node row152 tree151 tree153
theorem tree152_valid : tree152.Valid := ⟨row152_valid, tree151_valid, tree153_valid⟩

def tree155 : Tree := .node row155 Tree.empty Tree.empty
theorem tree155_valid : tree155.Valid := ⟨row155_valid, True.intro, True.intro⟩

def tree156 : Tree := .node row156 tree155 Tree.empty
theorem tree156_valid : tree156.Valid := ⟨row156_valid, tree155_valid, True.intro⟩

def tree158 : Tree := .node row158 Tree.empty Tree.empty
theorem tree158_valid : tree158.Valid := ⟨row158_valid, True.intro, True.intro⟩

def tree157 : Tree := .node row157 tree156 tree158
theorem tree157_valid : tree157.Valid := ⟨row157_valid, tree156_valid, tree158_valid⟩

def tree154 : Tree := .node row154 tree152 tree157
theorem tree154_valid : tree154.Valid := ⟨row154_valid, tree152_valid, tree157_valid⟩

def tree160 : Tree := .node row160 Tree.empty Tree.empty
theorem tree160_valid : tree160.Valid := ⟨row160_valid, True.intro, True.intro⟩

def tree161 : Tree := .node row161 tree160 Tree.empty
theorem tree161_valid : tree161.Valid := ⟨row161_valid, tree160_valid, True.intro⟩

def tree163 : Tree := .node row163 Tree.empty Tree.empty
theorem tree163_valid : tree163.Valid := ⟨row163_valid, True.intro, True.intro⟩

def tree162 : Tree := .node row162 tree161 tree163
theorem tree162_valid : tree162.Valid := ⟨row162_valid, tree161_valid, tree163_valid⟩

def tree165 : Tree := .node row165 Tree.empty Tree.empty
theorem tree165_valid : tree165.Valid := ⟨row165_valid, True.intro, True.intro⟩

def tree167 : Tree := .node row167 Tree.empty Tree.empty
theorem tree167_valid : tree167.Valid := ⟨row167_valid, True.intro, True.intro⟩

def tree166 : Tree := .node row166 tree165 tree167
theorem tree166_valid : tree166.Valid := ⟨row166_valid, tree165_valid, tree167_valid⟩

def tree164 : Tree := .node row164 tree162 tree166
theorem tree164_valid : tree164.Valid := ⟨row164_valid, tree162_valid, tree166_valid⟩

def tree159 : Tree := .node row159 tree154 tree164
theorem tree159_valid : tree159.Valid := ⟨row159_valid, tree154_valid, tree164_valid⟩

def tree169 : Tree := .node row169 Tree.empty Tree.empty
theorem tree169_valid : tree169.Valid := ⟨row169_valid, True.intro, True.intro⟩

def tree170 : Tree := .node row170 tree169 Tree.empty
theorem tree170_valid : tree170.Valid := ⟨row170_valid, tree169_valid, True.intro⟩

def tree172 : Tree := .node row172 Tree.empty Tree.empty
theorem tree172_valid : tree172.Valid := ⟨row172_valid, True.intro, True.intro⟩

def tree171 : Tree := .node row171 tree170 tree172
theorem tree171_valid : tree171.Valid := ⟨row171_valid, tree170_valid, tree172_valid⟩

def tree174 : Tree := .node row174 Tree.empty Tree.empty
theorem tree174_valid : tree174.Valid := ⟨row174_valid, True.intro, True.intro⟩

def tree175 : Tree := .node row175 tree174 Tree.empty
theorem tree175_valid : tree175.Valid := ⟨row175_valid, tree174_valid, True.intro⟩

def tree177 : Tree := .node row177 Tree.empty Tree.empty
theorem tree177_valid : tree177.Valid := ⟨row177_valid, True.intro, True.intro⟩

def tree176 : Tree := .node row176 tree175 tree177
theorem tree176_valid : tree176.Valid := ⟨row176_valid, tree175_valid, tree177_valid⟩

def tree173 : Tree := .node row173 tree171 tree176
theorem tree173_valid : tree173.Valid := ⟨row173_valid, tree171_valid, tree176_valid⟩

def tree179 : Tree := .node row179 Tree.empty Tree.empty
theorem tree179_valid : tree179.Valid := ⟨row179_valid, True.intro, True.intro⟩

def tree180 : Tree := .node row180 tree179 Tree.empty
theorem tree180_valid : tree180.Valid := ⟨row180_valid, tree179_valid, True.intro⟩

def tree182 : Tree := .node row182 Tree.empty Tree.empty
theorem tree182_valid : tree182.Valid := ⟨row182_valid, True.intro, True.intro⟩

def tree181 : Tree := .node row181 tree180 tree182
theorem tree181_valid : tree181.Valid := ⟨row181_valid, tree180_valid, tree182_valid⟩

def tree184 : Tree := .node row184 Tree.empty Tree.empty
theorem tree184_valid : tree184.Valid := ⟨row184_valid, True.intro, True.intro⟩

def tree186 : Tree := .node row186 Tree.empty Tree.empty
theorem tree186_valid : tree186.Valid := ⟨row186_valid, True.intro, True.intro⟩

def tree185 : Tree := .node row185 tree184 tree186
theorem tree185_valid : tree185.Valid := ⟨row185_valid, tree184_valid, tree186_valid⟩

def tree183 : Tree := .node row183 tree181 tree185
theorem tree183_valid : tree183.Valid := ⟨row183_valid, tree181_valid, tree185_valid⟩

def tree178 : Tree := .node row178 tree173 tree183
theorem tree178_valid : tree178.Valid := ⟨row178_valid, tree173_valid, tree183_valid⟩

def tree168 : Tree := .node row168 tree159 tree178
theorem tree168_valid : tree168.Valid := ⟨row168_valid, tree159_valid, tree178_valid⟩

def tree188 : Tree := .node row188 Tree.empty Tree.empty
theorem tree188_valid : tree188.Valid := ⟨row188_valid, True.intro, True.intro⟩

def tree189 : Tree := .node row189 tree188 Tree.empty
theorem tree189_valid : tree189.Valid := ⟨row189_valid, tree188_valid, True.intro⟩

def tree191 : Tree := .node row191 Tree.empty Tree.empty
theorem tree191_valid : tree191.Valid := ⟨row191_valid, True.intro, True.intro⟩

def tree190 : Tree := .node row190 tree189 tree191
theorem tree190_valid : tree190.Valid := ⟨row190_valid, tree189_valid, tree191_valid⟩

def tree193 : Tree := .node row193 Tree.empty Tree.empty
theorem tree193_valid : tree193.Valid := ⟨row193_valid, True.intro, True.intro⟩

def tree194 : Tree := .node row194 tree193 Tree.empty
theorem tree194_valid : tree194.Valid := ⟨row194_valid, tree193_valid, True.intro⟩

def tree196 : Tree := .node row196 Tree.empty Tree.empty
theorem tree196_valid : tree196.Valid := ⟨row196_valid, True.intro, True.intro⟩

def tree195 : Tree := .node row195 tree194 tree196
theorem tree195_valid : tree195.Valid := ⟨row195_valid, tree194_valid, tree196_valid⟩

def tree192 : Tree := .node row192 tree190 tree195
theorem tree192_valid : tree192.Valid := ⟨row192_valid, tree190_valid, tree195_valid⟩

def tree198 : Tree := .node row198 Tree.empty Tree.empty
theorem tree198_valid : tree198.Valid := ⟨row198_valid, True.intro, True.intro⟩

def tree199 : Tree := .node row199 tree198 Tree.empty
theorem tree199_valid : tree199.Valid := ⟨row199_valid, tree198_valid, True.intro⟩

def tree201 : Tree := .node row201 Tree.empty Tree.empty
theorem tree201_valid : tree201.Valid := ⟨row201_valid, True.intro, True.intro⟩

def tree200 : Tree := .node row200 tree199 tree201
theorem tree200_valid : tree200.Valid := ⟨row200_valid, tree199_valid, tree201_valid⟩

def tree203 : Tree := .node row203 Tree.empty Tree.empty
theorem tree203_valid : tree203.Valid := ⟨row203_valid, True.intro, True.intro⟩

def tree205 : Tree := .node row205 Tree.empty Tree.empty
theorem tree205_valid : tree205.Valid := ⟨row205_valid, True.intro, True.intro⟩

def tree204 : Tree := .node row204 tree203 tree205
theorem tree204_valid : tree204.Valid := ⟨row204_valid, tree203_valid, tree205_valid⟩

def tree202 : Tree := .node row202 tree200 tree204
theorem tree202_valid : tree202.Valid := ⟨row202_valid, tree200_valid, tree204_valid⟩

def tree197 : Tree := .node row197 tree192 tree202
theorem tree197_valid : tree197.Valid := ⟨row197_valid, tree192_valid, tree202_valid⟩

def tree207 : Tree := .node row207 Tree.empty Tree.empty
theorem tree207_valid : tree207.Valid := ⟨row207_valid, True.intro, True.intro⟩

def tree208 : Tree := .node row208 tree207 Tree.empty
theorem tree208_valid : tree208.Valid := ⟨row208_valid, tree207_valid, True.intro⟩

def tree210 : Tree := .node row210 Tree.empty Tree.empty
theorem tree210_valid : tree210.Valid := ⟨row210_valid, True.intro, True.intro⟩

def tree209 : Tree := .node row209 tree208 tree210
theorem tree209_valid : tree209.Valid := ⟨row209_valid, tree208_valid, tree210_valid⟩

def tree212 : Tree := .node row212 Tree.empty Tree.empty
theorem tree212_valid : tree212.Valid := ⟨row212_valid, True.intro, True.intro⟩

def tree214 : Tree := .node row214 Tree.empty Tree.empty
theorem tree214_valid : tree214.Valid := ⟨row214_valid, True.intro, True.intro⟩

def tree213 : Tree := .node row213 tree212 tree214
theorem tree213_valid : tree213.Valid := ⟨row213_valid, tree212_valid, tree214_valid⟩

def tree211 : Tree := .node row211 tree209 tree213
theorem tree211_valid : tree211.Valid := ⟨row211_valid, tree209_valid, tree213_valid⟩

def tree216 : Tree := .node row216 Tree.empty Tree.empty
theorem tree216_valid : tree216.Valid := ⟨row216_valid, True.intro, True.intro⟩

def tree217 : Tree := .node row217 tree216 Tree.empty
theorem tree217_valid : tree217.Valid := ⟨row217_valid, tree216_valid, True.intro⟩

def tree219 : Tree := .node row219 Tree.empty Tree.empty
theorem tree219_valid : tree219.Valid := ⟨row219_valid, True.intro, True.intro⟩

def tree218 : Tree := .node row218 tree217 tree219
theorem tree218_valid : tree218.Valid := ⟨row218_valid, tree217_valid, tree219_valid⟩

def tree221 : Tree := .node row221 Tree.empty Tree.empty
theorem tree221_valid : tree221.Valid := ⟨row221_valid, True.intro, True.intro⟩

def tree223 : Tree := .node row223 Tree.empty Tree.empty
theorem tree223_valid : tree223.Valid := ⟨row223_valid, True.intro, True.intro⟩

def tree222 : Tree := .node row222 tree221 tree223
theorem tree222_valid : tree222.Valid := ⟨row222_valid, tree221_valid, tree223_valid⟩

def tree220 : Tree := .node row220 tree218 tree222
theorem tree220_valid : tree220.Valid := ⟨row220_valid, tree218_valid, tree222_valid⟩

def tree215 : Tree := .node row215 tree211 tree220
theorem tree215_valid : tree215.Valid := ⟨row215_valid, tree211_valid, tree220_valid⟩

def tree206 : Tree := .node row206 tree197 tree215
theorem tree206_valid : tree206.Valid := ⟨row206_valid, tree197_valid, tree215_valid⟩

def tree187 : Tree := .node row187 tree168 tree206
theorem tree187_valid : tree187.Valid := ⟨row187_valid, tree168_valid, tree206_valid⟩

def tree225 : Tree := .node row225 Tree.empty Tree.empty
theorem tree225_valid : tree225.Valid := ⟨row225_valid, True.intro, True.intro⟩

def tree226 : Tree := .node row226 tree225 Tree.empty
theorem tree226_valid : tree226.Valid := ⟨row226_valid, tree225_valid, True.intro⟩

def tree228 : Tree := .node row228 Tree.empty Tree.empty
theorem tree228_valid : tree228.Valid := ⟨row228_valid, True.intro, True.intro⟩

def tree227 : Tree := .node row227 tree226 tree228
theorem tree227_valid : tree227.Valid := ⟨row227_valid, tree226_valid, tree228_valid⟩

def tree230 : Tree := .node row230 Tree.empty Tree.empty
theorem tree230_valid : tree230.Valid := ⟨row230_valid, True.intro, True.intro⟩

def tree231 : Tree := .node row231 tree230 Tree.empty
theorem tree231_valid : tree231.Valid := ⟨row231_valid, tree230_valid, True.intro⟩

def tree233 : Tree := .node row233 Tree.empty Tree.empty
theorem tree233_valid : tree233.Valid := ⟨row233_valid, True.intro, True.intro⟩

def tree232 : Tree := .node row232 tree231 tree233
theorem tree232_valid : tree232.Valid := ⟨row232_valid, tree231_valid, tree233_valid⟩

def tree229 : Tree := .node row229 tree227 tree232
theorem tree229_valid : tree229.Valid := ⟨row229_valid, tree227_valid, tree232_valid⟩

def tree235 : Tree := .node row235 Tree.empty Tree.empty
theorem tree235_valid : tree235.Valid := ⟨row235_valid, True.intro, True.intro⟩

def tree236 : Tree := .node row236 tree235 Tree.empty
theorem tree236_valid : tree236.Valid := ⟨row236_valid, tree235_valid, True.intro⟩

def tree238 : Tree := .node row238 Tree.empty Tree.empty
theorem tree238_valid : tree238.Valid := ⟨row238_valid, True.intro, True.intro⟩

def tree237 : Tree := .node row237 tree236 tree238
theorem tree237_valid : tree237.Valid := ⟨row237_valid, tree236_valid, tree238_valid⟩

def tree240 : Tree := .node row240 Tree.empty Tree.empty
theorem tree240_valid : tree240.Valid := ⟨row240_valid, True.intro, True.intro⟩

def tree242 : Tree := .node row242 Tree.empty Tree.empty
theorem tree242_valid : tree242.Valid := ⟨row242_valid, True.intro, True.intro⟩

def tree241 : Tree := .node row241 tree240 tree242
theorem tree241_valid : tree241.Valid := ⟨row241_valid, tree240_valid, tree242_valid⟩

def tree239 : Tree := .node row239 tree237 tree241
theorem tree239_valid : tree239.Valid := ⟨row239_valid, tree237_valid, tree241_valid⟩

def tree234 : Tree := .node row234 tree229 tree239
theorem tree234_valid : tree234.Valid := ⟨row234_valid, tree229_valid, tree239_valid⟩

def tree244 : Tree := .node row244 Tree.empty Tree.empty
theorem tree244_valid : tree244.Valid := ⟨row244_valid, True.intro, True.intro⟩

def tree245 : Tree := .node row245 tree244 Tree.empty
theorem tree245_valid : tree245.Valid := ⟨row245_valid, tree244_valid, True.intro⟩

def tree247 : Tree := .node row247 Tree.empty Tree.empty
theorem tree247_valid : tree247.Valid := ⟨row247_valid, True.intro, True.intro⟩

def tree246 : Tree := .node row246 tree245 tree247
theorem tree246_valid : tree246.Valid := ⟨row246_valid, tree245_valid, tree247_valid⟩

def tree249 : Tree := .node row249 Tree.empty Tree.empty
theorem tree249_valid : tree249.Valid := ⟨row249_valid, True.intro, True.intro⟩

def tree251 : Tree := .node row251 Tree.empty Tree.empty
theorem tree251_valid : tree251.Valid := ⟨row251_valid, True.intro, True.intro⟩

def tree250 : Tree := .node row250 tree249 tree251
theorem tree250_valid : tree250.Valid := ⟨row250_valid, tree249_valid, tree251_valid⟩

def tree248 : Tree := .node row248 tree246 tree250
theorem tree248_valid : tree248.Valid := ⟨row248_valid, tree246_valid, tree250_valid⟩

def tree253 : Tree := .node row253 Tree.empty Tree.empty
theorem tree253_valid : tree253.Valid := ⟨row253_valid, True.intro, True.intro⟩

def tree254 : Tree := .node row254 tree253 Tree.empty
theorem tree254_valid : tree254.Valid := ⟨row254_valid, tree253_valid, True.intro⟩

def tree256 : Tree := .node row256 Tree.empty Tree.empty
theorem tree256_valid : tree256.Valid := ⟨row256_valid, True.intro, True.intro⟩

def tree255 : Tree := .node row255 tree254 tree256
theorem tree255_valid : tree255.Valid := ⟨row255_valid, tree254_valid, tree256_valid⟩

def tree258 : Tree := .node row258 Tree.empty Tree.empty
theorem tree258_valid : tree258.Valid := ⟨row258_valid, True.intro, True.intro⟩

def tree260 : Tree := .node row260 Tree.empty Tree.empty
theorem tree260_valid : tree260.Valid := ⟨row260_valid, True.intro, True.intro⟩

def tree259 : Tree := .node row259 tree258 tree260
theorem tree259_valid : tree259.Valid := ⟨row259_valid, tree258_valid, tree260_valid⟩

def tree257 : Tree := .node row257 tree255 tree259
theorem tree257_valid : tree257.Valid := ⟨row257_valid, tree255_valid, tree259_valid⟩

def tree252 : Tree := .node row252 tree248 tree257
theorem tree252_valid : tree252.Valid := ⟨row252_valid, tree248_valid, tree257_valid⟩

def tree243 : Tree := .node row243 tree234 tree252
theorem tree243_valid : tree243.Valid := ⟨row243_valid, tree234_valid, tree252_valid⟩

def tree262 : Tree := .node row262 Tree.empty Tree.empty
theorem tree262_valid : tree262.Valid := ⟨row262_valid, True.intro, True.intro⟩

def tree263 : Tree := .node row263 tree262 Tree.empty
theorem tree263_valid : tree263.Valid := ⟨row263_valid, tree262_valid, True.intro⟩

def tree265 : Tree := .node row265 Tree.empty Tree.empty
theorem tree265_valid : tree265.Valid := ⟨row265_valid, True.intro, True.intro⟩

def tree264 : Tree := .node row264 tree263 tree265
theorem tree264_valid : tree264.Valid := ⟨row264_valid, tree263_valid, tree265_valid⟩

def tree267 : Tree := .node row267 Tree.empty Tree.empty
theorem tree267_valid : tree267.Valid := ⟨row267_valid, True.intro, True.intro⟩

def tree268 : Tree := .node row268 tree267 Tree.empty
theorem tree268_valid : tree268.Valid := ⟨row268_valid, tree267_valid, True.intro⟩

def tree270 : Tree := .node row270 Tree.empty Tree.empty
theorem tree270_valid : tree270.Valid := ⟨row270_valid, True.intro, True.intro⟩

def tree269 : Tree := .node row269 tree268 tree270
theorem tree269_valid : tree269.Valid := ⟨row269_valid, tree268_valid, tree270_valid⟩

def tree266 : Tree := .node row266 tree264 tree269
theorem tree266_valid : tree266.Valid := ⟨row266_valid, tree264_valid, tree269_valid⟩

def tree272 : Tree := .node row272 Tree.empty Tree.empty
theorem tree272_valid : tree272.Valid := ⟨row272_valid, True.intro, True.intro⟩

def tree273 : Tree := .node row273 tree272 Tree.empty
theorem tree273_valid : tree273.Valid := ⟨row273_valid, tree272_valid, True.intro⟩

def tree275 : Tree := .node row275 Tree.empty Tree.empty
theorem tree275_valid : tree275.Valid := ⟨row275_valid, True.intro, True.intro⟩

def tree274 : Tree := .node row274 tree273 tree275
theorem tree274_valid : tree274.Valid := ⟨row274_valid, tree273_valid, tree275_valid⟩

def tree277 : Tree := .node row277 Tree.empty Tree.empty
theorem tree277_valid : tree277.Valid := ⟨row277_valid, True.intro, True.intro⟩

def tree279 : Tree := .node row279 Tree.empty Tree.empty
theorem tree279_valid : tree279.Valid := ⟨row279_valid, True.intro, True.intro⟩

def tree278 : Tree := .node row278 tree277 tree279
theorem tree278_valid : tree278.Valid := ⟨row278_valid, tree277_valid, tree279_valid⟩

def tree276 : Tree := .node row276 tree274 tree278
theorem tree276_valid : tree276.Valid := ⟨row276_valid, tree274_valid, tree278_valid⟩

def tree271 : Tree := .node row271 tree266 tree276
theorem tree271_valid : tree271.Valid := ⟨row271_valid, tree266_valid, tree276_valid⟩

def tree281 : Tree := .node row281 Tree.empty Tree.empty
theorem tree281_valid : tree281.Valid := ⟨row281_valid, True.intro, True.intro⟩

def tree282 : Tree := .node row282 tree281 Tree.empty
theorem tree282_valid : tree282.Valid := ⟨row282_valid, tree281_valid, True.intro⟩

def tree284 : Tree := .node row284 Tree.empty Tree.empty
theorem tree284_valid : tree284.Valid := ⟨row284_valid, True.intro, True.intro⟩

def tree283 : Tree := .node row283 tree282 tree284
theorem tree283_valid : tree283.Valid := ⟨row283_valid, tree282_valid, tree284_valid⟩

def tree286 : Tree := .node row286 Tree.empty Tree.empty
theorem tree286_valid : tree286.Valid := ⟨row286_valid, True.intro, True.intro⟩

def tree288 : Tree := .node row288 Tree.empty Tree.empty
theorem tree288_valid : tree288.Valid := ⟨row288_valid, True.intro, True.intro⟩

def tree287 : Tree := .node row287 tree286 tree288
theorem tree287_valid : tree287.Valid := ⟨row287_valid, tree286_valid, tree288_valid⟩

def tree285 : Tree := .node row285 tree283 tree287
theorem tree285_valid : tree285.Valid := ⟨row285_valid, tree283_valid, tree287_valid⟩

def tree290 : Tree := .node row290 Tree.empty Tree.empty
theorem tree290_valid : tree290.Valid := ⟨row290_valid, True.intro, True.intro⟩

def tree291 : Tree := .node row291 tree290 Tree.empty
theorem tree291_valid : tree291.Valid := ⟨row291_valid, tree290_valid, True.intro⟩

def tree293 : Tree := .node row293 Tree.empty Tree.empty
theorem tree293_valid : tree293.Valid := ⟨row293_valid, True.intro, True.intro⟩

def tree292 : Tree := .node row292 tree291 tree293
theorem tree292_valid : tree292.Valid := ⟨row292_valid, tree291_valid, tree293_valid⟩

def tree295 : Tree := .node row295 Tree.empty Tree.empty
theorem tree295_valid : tree295.Valid := ⟨row295_valid, True.intro, True.intro⟩

def tree297 : Tree := .node row297 Tree.empty Tree.empty
theorem tree297_valid : tree297.Valid := ⟨row297_valid, True.intro, True.intro⟩

def tree296 : Tree := .node row296 tree295 tree297
theorem tree296_valid : tree296.Valid := ⟨row296_valid, tree295_valid, tree297_valid⟩

def tree294 : Tree := .node row294 tree292 tree296
theorem tree294_valid : tree294.Valid := ⟨row294_valid, tree292_valid, tree296_valid⟩

def tree289 : Tree := .node row289 tree285 tree294
theorem tree289_valid : tree289.Valid := ⟨row289_valid, tree285_valid, tree294_valid⟩

def tree280 : Tree := .node row280 tree271 tree289
theorem tree280_valid : tree280.Valid := ⟨row280_valid, tree271_valid, tree289_valid⟩

def tree261 : Tree := .node row261 tree243 tree280
theorem tree261_valid : tree261.Valid := ⟨row261_valid, tree243_valid, tree280_valid⟩

def tree224 : Tree := .node row224 tree187 tree261
theorem tree224_valid : tree224.Valid := ⟨row224_valid, tree187_valid, tree261_valid⟩

def tree149 : Tree := .node row149 tree74 tree224
theorem tree149_valid : tree149.Valid := ⟨row149_valid, tree74_valid, tree224_valid⟩

def tree299 : Tree := .node row299 Tree.empty Tree.empty
theorem tree299_valid : tree299.Valid := ⟨row299_valid, True.intro, True.intro⟩

def tree300 : Tree := .node row300 tree299 Tree.empty
theorem tree300_valid : tree300.Valid := ⟨row300_valid, tree299_valid, True.intro⟩

def tree302 : Tree := .node row302 Tree.empty Tree.empty
theorem tree302_valid : tree302.Valid := ⟨row302_valid, True.intro, True.intro⟩

def tree301 : Tree := .node row301 tree300 tree302
theorem tree301_valid : tree301.Valid := ⟨row301_valid, tree300_valid, tree302_valid⟩

def tree304 : Tree := .node row304 Tree.empty Tree.empty
theorem tree304_valid : tree304.Valid := ⟨row304_valid, True.intro, True.intro⟩

def tree305 : Tree := .node row305 tree304 Tree.empty
theorem tree305_valid : tree305.Valid := ⟨row305_valid, tree304_valid, True.intro⟩

def tree307 : Tree := .node row307 Tree.empty Tree.empty
theorem tree307_valid : tree307.Valid := ⟨row307_valid, True.intro, True.intro⟩

def tree306 : Tree := .node row306 tree305 tree307
theorem tree306_valid : tree306.Valid := ⟨row306_valid, tree305_valid, tree307_valid⟩

def tree303 : Tree := .node row303 tree301 tree306
theorem tree303_valid : tree303.Valid := ⟨row303_valid, tree301_valid, tree306_valid⟩

def tree309 : Tree := .node row309 Tree.empty Tree.empty
theorem tree309_valid : tree309.Valid := ⟨row309_valid, True.intro, True.intro⟩

def tree310 : Tree := .node row310 tree309 Tree.empty
theorem tree310_valid : tree310.Valid := ⟨row310_valid, tree309_valid, True.intro⟩

def tree312 : Tree := .node row312 Tree.empty Tree.empty
theorem tree312_valid : tree312.Valid := ⟨row312_valid, True.intro, True.intro⟩

def tree311 : Tree := .node row311 tree310 tree312
theorem tree311_valid : tree311.Valid := ⟨row311_valid, tree310_valid, tree312_valid⟩

def tree314 : Tree := .node row314 Tree.empty Tree.empty
theorem tree314_valid : tree314.Valid := ⟨row314_valid, True.intro, True.intro⟩

def tree316 : Tree := .node row316 Tree.empty Tree.empty
theorem tree316_valid : tree316.Valid := ⟨row316_valid, True.intro, True.intro⟩

def tree315 : Tree := .node row315 tree314 tree316
theorem tree315_valid : tree315.Valid := ⟨row315_valid, tree314_valid, tree316_valid⟩

def tree313 : Tree := .node row313 tree311 tree315
theorem tree313_valid : tree313.Valid := ⟨row313_valid, tree311_valid, tree315_valid⟩

def tree308 : Tree := .node row308 tree303 tree313
theorem tree308_valid : tree308.Valid := ⟨row308_valid, tree303_valid, tree313_valid⟩

def tree318 : Tree := .node row318 Tree.empty Tree.empty
theorem tree318_valid : tree318.Valid := ⟨row318_valid, True.intro, True.intro⟩

def tree319 : Tree := .node row319 tree318 Tree.empty
theorem tree319_valid : tree319.Valid := ⟨row319_valid, tree318_valid, True.intro⟩

def tree321 : Tree := .node row321 Tree.empty Tree.empty
theorem tree321_valid : tree321.Valid := ⟨row321_valid, True.intro, True.intro⟩

def tree320 : Tree := .node row320 tree319 tree321
theorem tree320_valid : tree320.Valid := ⟨row320_valid, tree319_valid, tree321_valid⟩

def tree323 : Tree := .node row323 Tree.empty Tree.empty
theorem tree323_valid : tree323.Valid := ⟨row323_valid, True.intro, True.intro⟩

def tree324 : Tree := .node row324 tree323 Tree.empty
theorem tree324_valid : tree324.Valid := ⟨row324_valid, tree323_valid, True.intro⟩

def tree326 : Tree := .node row326 Tree.empty Tree.empty
theorem tree326_valid : tree326.Valid := ⟨row326_valid, True.intro, True.intro⟩

def tree325 : Tree := .node row325 tree324 tree326
theorem tree325_valid : tree325.Valid := ⟨row325_valid, tree324_valid, tree326_valid⟩

def tree322 : Tree := .node row322 tree320 tree325
theorem tree322_valid : tree322.Valid := ⟨row322_valid, tree320_valid, tree325_valid⟩

def tree328 : Tree := .node row328 Tree.empty Tree.empty
theorem tree328_valid : tree328.Valid := ⟨row328_valid, True.intro, True.intro⟩

def tree329 : Tree := .node row329 tree328 Tree.empty
theorem tree329_valid : tree329.Valid := ⟨row329_valid, tree328_valid, True.intro⟩

def tree331 : Tree := .node row331 Tree.empty Tree.empty
theorem tree331_valid : tree331.Valid := ⟨row331_valid, True.intro, True.intro⟩

def tree330 : Tree := .node row330 tree329 tree331
theorem tree330_valid : tree330.Valid := ⟨row330_valid, tree329_valid, tree331_valid⟩

def tree333 : Tree := .node row333 Tree.empty Tree.empty
theorem tree333_valid : tree333.Valid := ⟨row333_valid, True.intro, True.intro⟩

def tree335 : Tree := .node row335 Tree.empty Tree.empty
theorem tree335_valid : tree335.Valid := ⟨row335_valid, True.intro, True.intro⟩

def tree334 : Tree := .node row334 tree333 tree335
theorem tree334_valid : tree334.Valid := ⟨row334_valid, tree333_valid, tree335_valid⟩

def tree332 : Tree := .node row332 tree330 tree334
theorem tree332_valid : tree332.Valid := ⟨row332_valid, tree330_valid, tree334_valid⟩

def tree327 : Tree := .node row327 tree322 tree332
theorem tree327_valid : tree327.Valid := ⟨row327_valid, tree322_valid, tree332_valid⟩

def tree317 : Tree := .node row317 tree308 tree327
theorem tree317_valid : tree317.Valid := ⟨row317_valid, tree308_valid, tree327_valid⟩

def tree337 : Tree := .node row337 Tree.empty Tree.empty
theorem tree337_valid : tree337.Valid := ⟨row337_valid, True.intro, True.intro⟩

def tree338 : Tree := .node row338 tree337 Tree.empty
theorem tree338_valid : tree338.Valid := ⟨row338_valid, tree337_valid, True.intro⟩

def tree340 : Tree := .node row340 Tree.empty Tree.empty
theorem tree340_valid : tree340.Valid := ⟨row340_valid, True.intro, True.intro⟩

def tree339 : Tree := .node row339 tree338 tree340
theorem tree339_valid : tree339.Valid := ⟨row339_valid, tree338_valid, tree340_valid⟩

def tree342 : Tree := .node row342 Tree.empty Tree.empty
theorem tree342_valid : tree342.Valid := ⟨row342_valid, True.intro, True.intro⟩

def tree343 : Tree := .node row343 tree342 Tree.empty
theorem tree343_valid : tree343.Valid := ⟨row343_valid, tree342_valid, True.intro⟩

def tree345 : Tree := .node row345 Tree.empty Tree.empty
theorem tree345_valid : tree345.Valid := ⟨row345_valid, True.intro, True.intro⟩

def tree344 : Tree := .node row344 tree343 tree345
theorem tree344_valid : tree344.Valid := ⟨row344_valid, tree343_valid, tree345_valid⟩

def tree341 : Tree := .node row341 tree339 tree344
theorem tree341_valid : tree341.Valid := ⟨row341_valid, tree339_valid, tree344_valid⟩

def tree347 : Tree := .node row347 Tree.empty Tree.empty
theorem tree347_valid : tree347.Valid := ⟨row347_valid, True.intro, True.intro⟩

def tree348 : Tree := .node row348 tree347 Tree.empty
theorem tree348_valid : tree348.Valid := ⟨row348_valid, tree347_valid, True.intro⟩

def tree350 : Tree := .node row350 Tree.empty Tree.empty
theorem tree350_valid : tree350.Valid := ⟨row350_valid, True.intro, True.intro⟩

def tree349 : Tree := .node row349 tree348 tree350
theorem tree349_valid : tree349.Valid := ⟨row349_valid, tree348_valid, tree350_valid⟩

def tree352 : Tree := .node row352 Tree.empty Tree.empty
theorem tree352_valid : tree352.Valid := ⟨row352_valid, True.intro, True.intro⟩

def tree354 : Tree := .node row354 Tree.empty Tree.empty
theorem tree354_valid : tree354.Valid := ⟨row354_valid, True.intro, True.intro⟩

def tree353 : Tree := .node row353 tree352 tree354
theorem tree353_valid : tree353.Valid := ⟨row353_valid, tree352_valid, tree354_valid⟩

def tree351 : Tree := .node row351 tree349 tree353
theorem tree351_valid : tree351.Valid := ⟨row351_valid, tree349_valid, tree353_valid⟩

def tree346 : Tree := .node row346 tree341 tree351
theorem tree346_valid : tree346.Valid := ⟨row346_valid, tree341_valid, tree351_valid⟩

def tree356 : Tree := .node row356 Tree.empty Tree.empty
theorem tree356_valid : tree356.Valid := ⟨row356_valid, True.intro, True.intro⟩

def tree357 : Tree := .node row357 tree356 Tree.empty
theorem tree357_valid : tree357.Valid := ⟨row357_valid, tree356_valid, True.intro⟩

def tree359 : Tree := .node row359 Tree.empty Tree.empty
theorem tree359_valid : tree359.Valid := ⟨row359_valid, True.intro, True.intro⟩

def tree358 : Tree := .node row358 tree357 tree359
theorem tree358_valid : tree358.Valid := ⟨row358_valid, tree357_valid, tree359_valid⟩

def tree361 : Tree := .node row361 Tree.empty Tree.empty
theorem tree361_valid : tree361.Valid := ⟨row361_valid, True.intro, True.intro⟩

def tree363 : Tree := .node row363 Tree.empty Tree.empty
theorem tree363_valid : tree363.Valid := ⟨row363_valid, True.intro, True.intro⟩

def tree362 : Tree := .node row362 tree361 tree363
theorem tree362_valid : tree362.Valid := ⟨row362_valid, tree361_valid, tree363_valid⟩

def tree360 : Tree := .node row360 tree358 tree362
theorem tree360_valid : tree360.Valid := ⟨row360_valid, tree358_valid, tree362_valid⟩

def tree365 : Tree := .node row365 Tree.empty Tree.empty
theorem tree365_valid : tree365.Valid := ⟨row365_valid, True.intro, True.intro⟩

def tree366 : Tree := .node row366 tree365 Tree.empty
theorem tree366_valid : tree366.Valid := ⟨row366_valid, tree365_valid, True.intro⟩

def tree368 : Tree := .node row368 Tree.empty Tree.empty
theorem tree368_valid : tree368.Valid := ⟨row368_valid, True.intro, True.intro⟩

def tree367 : Tree := .node row367 tree366 tree368
theorem tree367_valid : tree367.Valid := ⟨row367_valid, tree366_valid, tree368_valid⟩

def tree370 : Tree := .node row370 Tree.empty Tree.empty
theorem tree370_valid : tree370.Valid := ⟨row370_valid, True.intro, True.intro⟩

def tree372 : Tree := .node row372 Tree.empty Tree.empty
theorem tree372_valid : tree372.Valid := ⟨row372_valid, True.intro, True.intro⟩

def tree371 : Tree := .node row371 tree370 tree372
theorem tree371_valid : tree371.Valid := ⟨row371_valid, tree370_valid, tree372_valid⟩

def tree369 : Tree := .node row369 tree367 tree371
theorem tree369_valid : tree369.Valid := ⟨row369_valid, tree367_valid, tree371_valid⟩

def tree364 : Tree := .node row364 tree360 tree369
theorem tree364_valid : tree364.Valid := ⟨row364_valid, tree360_valid, tree369_valid⟩

def tree355 : Tree := .node row355 tree346 tree364
theorem tree355_valid : tree355.Valid := ⟨row355_valid, tree346_valid, tree364_valid⟩

def tree336 : Tree := .node row336 tree317 tree355
theorem tree336_valid : tree336.Valid := ⟨row336_valid, tree317_valid, tree355_valid⟩

def tree374 : Tree := .node row374 Tree.empty Tree.empty
theorem tree374_valid : tree374.Valid := ⟨row374_valid, True.intro, True.intro⟩

def tree375 : Tree := .node row375 tree374 Tree.empty
theorem tree375_valid : tree375.Valid := ⟨row375_valid, tree374_valid, True.intro⟩

def tree377 : Tree := .node row377 Tree.empty Tree.empty
theorem tree377_valid : tree377.Valid := ⟨row377_valid, True.intro, True.intro⟩

def tree376 : Tree := .node row376 tree375 tree377
theorem tree376_valid : tree376.Valid := ⟨row376_valid, tree375_valid, tree377_valid⟩

def tree379 : Tree := .node row379 Tree.empty Tree.empty
theorem tree379_valid : tree379.Valid := ⟨row379_valid, True.intro, True.intro⟩

def tree380 : Tree := .node row380 tree379 Tree.empty
theorem tree380_valid : tree380.Valid := ⟨row380_valid, tree379_valid, True.intro⟩

def tree382 : Tree := .node row382 Tree.empty Tree.empty
theorem tree382_valid : tree382.Valid := ⟨row382_valid, True.intro, True.intro⟩

def tree381 : Tree := .node row381 tree380 tree382
theorem tree381_valid : tree381.Valid := ⟨row381_valid, tree380_valid, tree382_valid⟩

def tree378 : Tree := .node row378 tree376 tree381
theorem tree378_valid : tree378.Valid := ⟨row378_valid, tree376_valid, tree381_valid⟩

def tree384 : Tree := .node row384 Tree.empty Tree.empty
theorem tree384_valid : tree384.Valid := ⟨row384_valid, True.intro, True.intro⟩

def tree385 : Tree := .node row385 tree384 Tree.empty
theorem tree385_valid : tree385.Valid := ⟨row385_valid, tree384_valid, True.intro⟩

def tree387 : Tree := .node row387 Tree.empty Tree.empty
theorem tree387_valid : tree387.Valid := ⟨row387_valid, True.intro, True.intro⟩

def tree386 : Tree := .node row386 tree385 tree387
theorem tree386_valid : tree386.Valid := ⟨row386_valid, tree385_valid, tree387_valid⟩

def tree389 : Tree := .node row389 Tree.empty Tree.empty
theorem tree389_valid : tree389.Valid := ⟨row389_valid, True.intro, True.intro⟩

def tree391 : Tree := .node row391 Tree.empty Tree.empty
theorem tree391_valid : tree391.Valid := ⟨row391_valid, True.intro, True.intro⟩

def tree390 : Tree := .node row390 tree389 tree391
theorem tree390_valid : tree390.Valid := ⟨row390_valid, tree389_valid, tree391_valid⟩

def tree388 : Tree := .node row388 tree386 tree390
theorem tree388_valid : tree388.Valid := ⟨row388_valid, tree386_valid, tree390_valid⟩

def tree383 : Tree := .node row383 tree378 tree388
theorem tree383_valid : tree383.Valid := ⟨row383_valid, tree378_valid, tree388_valid⟩

def tree393 : Tree := .node row393 Tree.empty Tree.empty
theorem tree393_valid : tree393.Valid := ⟨row393_valid, True.intro, True.intro⟩

def tree394 : Tree := .node row394 tree393 Tree.empty
theorem tree394_valid : tree394.Valid := ⟨row394_valid, tree393_valid, True.intro⟩

def tree396 : Tree := .node row396 Tree.empty Tree.empty
theorem tree396_valid : tree396.Valid := ⟨row396_valid, True.intro, True.intro⟩

def tree395 : Tree := .node row395 tree394 tree396
theorem tree395_valid : tree395.Valid := ⟨row395_valid, tree394_valid, tree396_valid⟩

def tree398 : Tree := .node row398 Tree.empty Tree.empty
theorem tree398_valid : tree398.Valid := ⟨row398_valid, True.intro, True.intro⟩

def tree400 : Tree := .node row400 Tree.empty Tree.empty
theorem tree400_valid : tree400.Valid := ⟨row400_valid, True.intro, True.intro⟩

def tree399 : Tree := .node row399 tree398 tree400
theorem tree399_valid : tree399.Valid := ⟨row399_valid, tree398_valid, tree400_valid⟩

def tree397 : Tree := .node row397 tree395 tree399
theorem tree397_valid : tree397.Valid := ⟨row397_valid, tree395_valid, tree399_valid⟩

def tree402 : Tree := .node row402 Tree.empty Tree.empty
theorem tree402_valid : tree402.Valid := ⟨row402_valid, True.intro, True.intro⟩

def tree403 : Tree := .node row403 tree402 Tree.empty
theorem tree403_valid : tree403.Valid := ⟨row403_valid, tree402_valid, True.intro⟩

def tree405 : Tree := .node row405 Tree.empty Tree.empty
theorem tree405_valid : tree405.Valid := ⟨row405_valid, True.intro, True.intro⟩

def tree404 : Tree := .node row404 tree403 tree405
theorem tree404_valid : tree404.Valid := ⟨row404_valid, tree403_valid, tree405_valid⟩

def tree407 : Tree := .node row407 Tree.empty Tree.empty
theorem tree407_valid : tree407.Valid := ⟨row407_valid, True.intro, True.intro⟩

def tree409 : Tree := .node row409 Tree.empty Tree.empty
theorem tree409_valid : tree409.Valid := ⟨row409_valid, True.intro, True.intro⟩

def tree408 : Tree := .node row408 tree407 tree409
theorem tree408_valid : tree408.Valid := ⟨row408_valid, tree407_valid, tree409_valid⟩

def tree406 : Tree := .node row406 tree404 tree408
theorem tree406_valid : tree406.Valid := ⟨row406_valid, tree404_valid, tree408_valid⟩

def tree401 : Tree := .node row401 tree397 tree406
theorem tree401_valid : tree401.Valid := ⟨row401_valid, tree397_valid, tree406_valid⟩

def tree392 : Tree := .node row392 tree383 tree401
theorem tree392_valid : tree392.Valid := ⟨row392_valid, tree383_valid, tree401_valid⟩

def tree411 : Tree := .node row411 Tree.empty Tree.empty
theorem tree411_valid : tree411.Valid := ⟨row411_valid, True.intro, True.intro⟩

def tree412 : Tree := .node row412 tree411 Tree.empty
theorem tree412_valid : tree412.Valid := ⟨row412_valid, tree411_valid, True.intro⟩

def tree414 : Tree := .node row414 Tree.empty Tree.empty
theorem tree414_valid : tree414.Valid := ⟨row414_valid, True.intro, True.intro⟩

def tree413 : Tree := .node row413 tree412 tree414
theorem tree413_valid : tree413.Valid := ⟨row413_valid, tree412_valid, tree414_valid⟩

def tree416 : Tree := .node row416 Tree.empty Tree.empty
theorem tree416_valid : tree416.Valid := ⟨row416_valid, True.intro, True.intro⟩

def tree417 : Tree := .node row417 tree416 Tree.empty
theorem tree417_valid : tree417.Valid := ⟨row417_valid, tree416_valid, True.intro⟩

def tree419 : Tree := .node row419 Tree.empty Tree.empty
theorem tree419_valid : tree419.Valid := ⟨row419_valid, True.intro, True.intro⟩

def tree418 : Tree := .node row418 tree417 tree419
theorem tree418_valid : tree418.Valid := ⟨row418_valid, tree417_valid, tree419_valid⟩

def tree415 : Tree := .node row415 tree413 tree418
theorem tree415_valid : tree415.Valid := ⟨row415_valid, tree413_valid, tree418_valid⟩

def tree421 : Tree := .node row421 Tree.empty Tree.empty
theorem tree421_valid : tree421.Valid := ⟨row421_valid, True.intro, True.intro⟩

def tree422 : Tree := .node row422 tree421 Tree.empty
theorem tree422_valid : tree422.Valid := ⟨row422_valid, tree421_valid, True.intro⟩

def tree424 : Tree := .node row424 Tree.empty Tree.empty
theorem tree424_valid : tree424.Valid := ⟨row424_valid, True.intro, True.intro⟩

def tree423 : Tree := .node row423 tree422 tree424
theorem tree423_valid : tree423.Valid := ⟨row423_valid, tree422_valid, tree424_valid⟩

def tree426 : Tree := .node row426 Tree.empty Tree.empty
theorem tree426_valid : tree426.Valid := ⟨row426_valid, True.intro, True.intro⟩

def tree428 : Tree := .node row428 Tree.empty Tree.empty
theorem tree428_valid : tree428.Valid := ⟨row428_valid, True.intro, True.intro⟩

def tree427 : Tree := .node row427 tree426 tree428
theorem tree427_valid : tree427.Valid := ⟨row427_valid, tree426_valid, tree428_valid⟩

def tree425 : Tree := .node row425 tree423 tree427
theorem tree425_valid : tree425.Valid := ⟨row425_valid, tree423_valid, tree427_valid⟩

def tree420 : Tree := .node row420 tree415 tree425
theorem tree420_valid : tree420.Valid := ⟨row420_valid, tree415_valid, tree425_valid⟩

def tree430 : Tree := .node row430 Tree.empty Tree.empty
theorem tree430_valid : tree430.Valid := ⟨row430_valid, True.intro, True.intro⟩

def tree431 : Tree := .node row431 tree430 Tree.empty
theorem tree431_valid : tree431.Valid := ⟨row431_valid, tree430_valid, True.intro⟩

def tree433 : Tree := .node row433 Tree.empty Tree.empty
theorem tree433_valid : tree433.Valid := ⟨row433_valid, True.intro, True.intro⟩

def tree432 : Tree := .node row432 tree431 tree433
theorem tree432_valid : tree432.Valid := ⟨row432_valid, tree431_valid, tree433_valid⟩

def tree435 : Tree := .node row435 Tree.empty Tree.empty
theorem tree435_valid : tree435.Valid := ⟨row435_valid, True.intro, True.intro⟩

def tree437 : Tree := .node row437 Tree.empty Tree.empty
theorem tree437_valid : tree437.Valid := ⟨row437_valid, True.intro, True.intro⟩

def tree436 : Tree := .node row436 tree435 tree437
theorem tree436_valid : tree436.Valid := ⟨row436_valid, tree435_valid, tree437_valid⟩

def tree434 : Tree := .node row434 tree432 tree436
theorem tree434_valid : tree434.Valid := ⟨row434_valid, tree432_valid, tree436_valid⟩

def tree439 : Tree := .node row439 Tree.empty Tree.empty
theorem tree439_valid : tree439.Valid := ⟨row439_valid, True.intro, True.intro⟩

def tree440 : Tree := .node row440 tree439 Tree.empty
theorem tree440_valid : tree440.Valid := ⟨row440_valid, tree439_valid, True.intro⟩

def tree442 : Tree := .node row442 Tree.empty Tree.empty
theorem tree442_valid : tree442.Valid := ⟨row442_valid, True.intro, True.intro⟩

def tree441 : Tree := .node row441 tree440 tree442
theorem tree441_valid : tree441.Valid := ⟨row441_valid, tree440_valid, tree442_valid⟩

def tree444 : Tree := .node row444 Tree.empty Tree.empty
theorem tree444_valid : tree444.Valid := ⟨row444_valid, True.intro, True.intro⟩

def tree446 : Tree := .node row446 Tree.empty Tree.empty
theorem tree446_valid : tree446.Valid := ⟨row446_valid, True.intro, True.intro⟩

def tree445 : Tree := .node row445 tree444 tree446
theorem tree445_valid : tree445.Valid := ⟨row445_valid, tree444_valid, tree446_valid⟩

def tree443 : Tree := .node row443 tree441 tree445
theorem tree443_valid : tree443.Valid := ⟨row443_valid, tree441_valid, tree445_valid⟩

def tree438 : Tree := .node row438 tree434 tree443
theorem tree438_valid : tree438.Valid := ⟨row438_valid, tree434_valid, tree443_valid⟩

def tree429 : Tree := .node row429 tree420 tree438
theorem tree429_valid : tree429.Valid := ⟨row429_valid, tree420_valid, tree438_valid⟩

def tree410 : Tree := .node row410 tree392 tree429
theorem tree410_valid : tree410.Valid := ⟨row410_valid, tree392_valid, tree429_valid⟩

def tree373 : Tree := .node row373 tree336 tree410
theorem tree373_valid : tree373.Valid := ⟨row373_valid, tree336_valid, tree410_valid⟩

def tree448 : Tree := .node row448 Tree.empty Tree.empty
theorem tree448_valid : tree448.Valid := ⟨row448_valid, True.intro, True.intro⟩

def tree449 : Tree := .node row449 tree448 Tree.empty
theorem tree449_valid : tree449.Valid := ⟨row449_valid, tree448_valid, True.intro⟩

def tree451 : Tree := .node row451 Tree.empty Tree.empty
theorem tree451_valid : tree451.Valid := ⟨row451_valid, True.intro, True.intro⟩

def tree450 : Tree := .node row450 tree449 tree451
theorem tree450_valid : tree450.Valid := ⟨row450_valid, tree449_valid, tree451_valid⟩

def tree453 : Tree := .node row453 Tree.empty Tree.empty
theorem tree453_valid : tree453.Valid := ⟨row453_valid, True.intro, True.intro⟩

def tree454 : Tree := .node row454 tree453 Tree.empty
theorem tree454_valid : tree454.Valid := ⟨row454_valid, tree453_valid, True.intro⟩

def tree456 : Tree := .node row456 Tree.empty Tree.empty
theorem tree456_valid : tree456.Valid := ⟨row456_valid, True.intro, True.intro⟩

def tree455 : Tree := .node row455 tree454 tree456
theorem tree455_valid : tree455.Valid := ⟨row455_valid, tree454_valid, tree456_valid⟩

def tree452 : Tree := .node row452 tree450 tree455
theorem tree452_valid : tree452.Valid := ⟨row452_valid, tree450_valid, tree455_valid⟩

def tree458 : Tree := .node row458 Tree.empty Tree.empty
theorem tree458_valid : tree458.Valid := ⟨row458_valid, True.intro, True.intro⟩

def tree459 : Tree := .node row459 tree458 Tree.empty
theorem tree459_valid : tree459.Valid := ⟨row459_valid, tree458_valid, True.intro⟩

def tree461 : Tree := .node row461 Tree.empty Tree.empty
theorem tree461_valid : tree461.Valid := ⟨row461_valid, True.intro, True.intro⟩

def tree460 : Tree := .node row460 tree459 tree461
theorem tree460_valid : tree460.Valid := ⟨row460_valid, tree459_valid, tree461_valid⟩

def tree463 : Tree := .node row463 Tree.empty Tree.empty
theorem tree463_valid : tree463.Valid := ⟨row463_valid, True.intro, True.intro⟩

def tree465 : Tree := .node row465 Tree.empty Tree.empty
theorem tree465_valid : tree465.Valid := ⟨row465_valid, True.intro, True.intro⟩

def tree464 : Tree := .node row464 tree463 tree465
theorem tree464_valid : tree464.Valid := ⟨row464_valid, tree463_valid, tree465_valid⟩

def tree462 : Tree := .node row462 tree460 tree464
theorem tree462_valid : tree462.Valid := ⟨row462_valid, tree460_valid, tree464_valid⟩

def tree457 : Tree := .node row457 tree452 tree462
theorem tree457_valid : tree457.Valid := ⟨row457_valid, tree452_valid, tree462_valid⟩

def tree467 : Tree := .node row467 Tree.empty Tree.empty
theorem tree467_valid : tree467.Valid := ⟨row467_valid, True.intro, True.intro⟩

def tree468 : Tree := .node row468 tree467 Tree.empty
theorem tree468_valid : tree468.Valid := ⟨row468_valid, tree467_valid, True.intro⟩

def tree470 : Tree := .node row470 Tree.empty Tree.empty
theorem tree470_valid : tree470.Valid := ⟨row470_valid, True.intro, True.intro⟩

def tree469 : Tree := .node row469 tree468 tree470
theorem tree469_valid : tree469.Valid := ⟨row469_valid, tree468_valid, tree470_valid⟩

def tree472 : Tree := .node row472 Tree.empty Tree.empty
theorem tree472_valid : tree472.Valid := ⟨row472_valid, True.intro, True.intro⟩

def tree473 : Tree := .node row473 tree472 Tree.empty
theorem tree473_valid : tree473.Valid := ⟨row473_valid, tree472_valid, True.intro⟩

def tree475 : Tree := .node row475 Tree.empty Tree.empty
theorem tree475_valid : tree475.Valid := ⟨row475_valid, True.intro, True.intro⟩

def tree474 : Tree := .node row474 tree473 tree475
theorem tree474_valid : tree474.Valid := ⟨row474_valid, tree473_valid, tree475_valid⟩

def tree471 : Tree := .node row471 tree469 tree474
theorem tree471_valid : tree471.Valid := ⟨row471_valid, tree469_valid, tree474_valid⟩

def tree477 : Tree := .node row477 Tree.empty Tree.empty
theorem tree477_valid : tree477.Valid := ⟨row477_valid, True.intro, True.intro⟩

def tree478 : Tree := .node row478 tree477 Tree.empty
theorem tree478_valid : tree478.Valid := ⟨row478_valid, tree477_valid, True.intro⟩

def tree480 : Tree := .node row480 Tree.empty Tree.empty
theorem tree480_valid : tree480.Valid := ⟨row480_valid, True.intro, True.intro⟩

def tree479 : Tree := .node row479 tree478 tree480
theorem tree479_valid : tree479.Valid := ⟨row479_valid, tree478_valid, tree480_valid⟩

def tree482 : Tree := .node row482 Tree.empty Tree.empty
theorem tree482_valid : tree482.Valid := ⟨row482_valid, True.intro, True.intro⟩

def tree484 : Tree := .node row484 Tree.empty Tree.empty
theorem tree484_valid : tree484.Valid := ⟨row484_valid, True.intro, True.intro⟩

def tree483 : Tree := .node row483 tree482 tree484
theorem tree483_valid : tree483.Valid := ⟨row483_valid, tree482_valid, tree484_valid⟩

def tree481 : Tree := .node row481 tree479 tree483
theorem tree481_valid : tree481.Valid := ⟨row481_valid, tree479_valid, tree483_valid⟩

def tree476 : Tree := .node row476 tree471 tree481
theorem tree476_valid : tree476.Valid := ⟨row476_valid, tree471_valid, tree481_valid⟩

def tree466 : Tree := .node row466 tree457 tree476
theorem tree466_valid : tree466.Valid := ⟨row466_valid, tree457_valid, tree476_valid⟩

def tree486 : Tree := .node row486 Tree.empty Tree.empty
theorem tree486_valid : tree486.Valid := ⟨row486_valid, True.intro, True.intro⟩

def tree487 : Tree := .node row487 tree486 Tree.empty
theorem tree487_valid : tree487.Valid := ⟨row487_valid, tree486_valid, True.intro⟩

def tree489 : Tree := .node row489 Tree.empty Tree.empty
theorem tree489_valid : tree489.Valid := ⟨row489_valid, True.intro, True.intro⟩

def tree488 : Tree := .node row488 tree487 tree489
theorem tree488_valid : tree488.Valid := ⟨row488_valid, tree487_valid, tree489_valid⟩

def tree491 : Tree := .node row491 Tree.empty Tree.empty
theorem tree491_valid : tree491.Valid := ⟨row491_valid, True.intro, True.intro⟩

def tree492 : Tree := .node row492 tree491 Tree.empty
theorem tree492_valid : tree492.Valid := ⟨row492_valid, tree491_valid, True.intro⟩

def tree494 : Tree := .node row494 Tree.empty Tree.empty
theorem tree494_valid : tree494.Valid := ⟨row494_valid, True.intro, True.intro⟩

def tree493 : Tree := .node row493 tree492 tree494
theorem tree493_valid : tree493.Valid := ⟨row493_valid, tree492_valid, tree494_valid⟩

def tree490 : Tree := .node row490 tree488 tree493
theorem tree490_valid : tree490.Valid := ⟨row490_valid, tree488_valid, tree493_valid⟩

def tree496 : Tree := .node row496 Tree.empty Tree.empty
theorem tree496_valid : tree496.Valid := ⟨row496_valid, True.intro, True.intro⟩

def tree497 : Tree := .node row497 tree496 Tree.empty
theorem tree497_valid : tree497.Valid := ⟨row497_valid, tree496_valid, True.intro⟩

def tree499 : Tree := .node row499 Tree.empty Tree.empty
theorem tree499_valid : tree499.Valid := ⟨row499_valid, True.intro, True.intro⟩

def tree498 : Tree := .node row498 tree497 tree499
theorem tree498_valid : tree498.Valid := ⟨row498_valid, tree497_valid, tree499_valid⟩

def tree501 : Tree := .node row501 Tree.empty Tree.empty
theorem tree501_valid : tree501.Valid := ⟨row501_valid, True.intro, True.intro⟩

def tree503 : Tree := .node row503 Tree.empty Tree.empty
theorem tree503_valid : tree503.Valid := ⟨row503_valid, True.intro, True.intro⟩

def tree502 : Tree := .node row502 tree501 tree503
theorem tree502_valid : tree502.Valid := ⟨row502_valid, tree501_valid, tree503_valid⟩

def tree500 : Tree := .node row500 tree498 tree502
theorem tree500_valid : tree500.Valid := ⟨row500_valid, tree498_valid, tree502_valid⟩

def tree495 : Tree := .node row495 tree490 tree500
theorem tree495_valid : tree495.Valid := ⟨row495_valid, tree490_valid, tree500_valid⟩

def tree505 : Tree := .node row505 Tree.empty Tree.empty
theorem tree505_valid : tree505.Valid := ⟨row505_valid, True.intro, True.intro⟩

def tree506 : Tree := .node row506 tree505 Tree.empty
theorem tree506_valid : tree506.Valid := ⟨row506_valid, tree505_valid, True.intro⟩

def tree508 : Tree := .node row508 Tree.empty Tree.empty
theorem tree508_valid : tree508.Valid := ⟨row508_valid, True.intro, True.intro⟩

def tree507 : Tree := .node row507 tree506 tree508
theorem tree507_valid : tree507.Valid := ⟨row507_valid, tree506_valid, tree508_valid⟩

def tree510 : Tree := .node row510 Tree.empty Tree.empty
theorem tree510_valid : tree510.Valid := ⟨row510_valid, True.intro, True.intro⟩

def tree512 : Tree := .node row512 Tree.empty Tree.empty
theorem tree512_valid : tree512.Valid := ⟨row512_valid, True.intro, True.intro⟩

def tree511 : Tree := .node row511 tree510 tree512
theorem tree511_valid : tree511.Valid := ⟨row511_valid, tree510_valid, tree512_valid⟩

def tree509 : Tree := .node row509 tree507 tree511
theorem tree509_valid : tree509.Valid := ⟨row509_valid, tree507_valid, tree511_valid⟩

def tree514 : Tree := .node row514 Tree.empty Tree.empty
theorem tree514_valid : tree514.Valid := ⟨row514_valid, True.intro, True.intro⟩

def tree515 : Tree := .node row515 tree514 Tree.empty
theorem tree515_valid : tree515.Valid := ⟨row515_valid, tree514_valid, True.intro⟩

def tree517 : Tree := .node row517 Tree.empty Tree.empty
theorem tree517_valid : tree517.Valid := ⟨row517_valid, True.intro, True.intro⟩

def tree516 : Tree := .node row516 tree515 tree517
theorem tree516_valid : tree516.Valid := ⟨row516_valid, tree515_valid, tree517_valid⟩

def tree519 : Tree := .node row519 Tree.empty Tree.empty
theorem tree519_valid : tree519.Valid := ⟨row519_valid, True.intro, True.intro⟩

def tree521 : Tree := .node row521 Tree.empty Tree.empty
theorem tree521_valid : tree521.Valid := ⟨row521_valid, True.intro, True.intro⟩

def tree520 : Tree := .node row520 tree519 tree521
theorem tree520_valid : tree520.Valid := ⟨row520_valid, tree519_valid, tree521_valid⟩

def tree518 : Tree := .node row518 tree516 tree520
theorem tree518_valid : tree518.Valid := ⟨row518_valid, tree516_valid, tree520_valid⟩

def tree513 : Tree := .node row513 tree509 tree518
theorem tree513_valid : tree513.Valid := ⟨row513_valid, tree509_valid, tree518_valid⟩

def tree504 : Tree := .node row504 tree495 tree513
theorem tree504_valid : tree504.Valid := ⟨row504_valid, tree495_valid, tree513_valid⟩

def tree485 : Tree := .node row485 tree466 tree504
theorem tree485_valid : tree485.Valid := ⟨row485_valid, tree466_valid, tree504_valid⟩

def tree523 : Tree := .node row523 Tree.empty Tree.empty
theorem tree523_valid : tree523.Valid := ⟨row523_valid, True.intro, True.intro⟩

def tree524 : Tree := .node row524 tree523 Tree.empty
theorem tree524_valid : tree524.Valid := ⟨row524_valid, tree523_valid, True.intro⟩

def tree526 : Tree := .node row526 Tree.empty Tree.empty
theorem tree526_valid : tree526.Valid := ⟨row526_valid, True.intro, True.intro⟩

def tree525 : Tree := .node row525 tree524 tree526
theorem tree525_valid : tree525.Valid := ⟨row525_valid, tree524_valid, tree526_valid⟩

def tree528 : Tree := .node row528 Tree.empty Tree.empty
theorem tree528_valid : tree528.Valid := ⟨row528_valid, True.intro, True.intro⟩

def tree529 : Tree := .node row529 tree528 Tree.empty
theorem tree529_valid : tree529.Valid := ⟨row529_valid, tree528_valid, True.intro⟩

def tree531 : Tree := .node row531 Tree.empty Tree.empty
theorem tree531_valid : tree531.Valid := ⟨row531_valid, True.intro, True.intro⟩

def tree530 : Tree := .node row530 tree529 tree531
theorem tree530_valid : tree530.Valid := ⟨row530_valid, tree529_valid, tree531_valid⟩

def tree527 : Tree := .node row527 tree525 tree530
theorem tree527_valid : tree527.Valid := ⟨row527_valid, tree525_valid, tree530_valid⟩

def tree533 : Tree := .node row533 Tree.empty Tree.empty
theorem tree533_valid : tree533.Valid := ⟨row533_valid, True.intro, True.intro⟩

def tree534 : Tree := .node row534 tree533 Tree.empty
theorem tree534_valid : tree534.Valid := ⟨row534_valid, tree533_valid, True.intro⟩

def tree536 : Tree := .node row536 Tree.empty Tree.empty
theorem tree536_valid : tree536.Valid := ⟨row536_valid, True.intro, True.intro⟩

def tree535 : Tree := .node row535 tree534 tree536
theorem tree535_valid : tree535.Valid := ⟨row535_valid, tree534_valid, tree536_valid⟩

def tree538 : Tree := .node row538 Tree.empty Tree.empty
theorem tree538_valid : tree538.Valid := ⟨row538_valid, True.intro, True.intro⟩

def tree540 : Tree := .node row540 Tree.empty Tree.empty
theorem tree540_valid : tree540.Valid := ⟨row540_valid, True.intro, True.intro⟩

def tree539 : Tree := .node row539 tree538 tree540
theorem tree539_valid : tree539.Valid := ⟨row539_valid, tree538_valid, tree540_valid⟩

def tree537 : Tree := .node row537 tree535 tree539
theorem tree537_valid : tree537.Valid := ⟨row537_valid, tree535_valid, tree539_valid⟩

def tree532 : Tree := .node row532 tree527 tree537
theorem tree532_valid : tree532.Valid := ⟨row532_valid, tree527_valid, tree537_valid⟩

def tree542 : Tree := .node row542 Tree.empty Tree.empty
theorem tree542_valid : tree542.Valid := ⟨row542_valid, True.intro, True.intro⟩

def tree543 : Tree := .node row543 tree542 Tree.empty
theorem tree543_valid : tree543.Valid := ⟨row543_valid, tree542_valid, True.intro⟩

def tree545 : Tree := .node row545 Tree.empty Tree.empty
theorem tree545_valid : tree545.Valid := ⟨row545_valid, True.intro, True.intro⟩

def tree544 : Tree := .node row544 tree543 tree545
theorem tree544_valid : tree544.Valid := ⟨row544_valid, tree543_valid, tree545_valid⟩

def tree547 : Tree := .node row547 Tree.empty Tree.empty
theorem tree547_valid : tree547.Valid := ⟨row547_valid, True.intro, True.intro⟩

def tree549 : Tree := .node row549 Tree.empty Tree.empty
theorem tree549_valid : tree549.Valid := ⟨row549_valid, True.intro, True.intro⟩

def tree548 : Tree := .node row548 tree547 tree549
theorem tree548_valid : tree548.Valid := ⟨row548_valid, tree547_valid, tree549_valid⟩

def tree546 : Tree := .node row546 tree544 tree548
theorem tree546_valid : tree546.Valid := ⟨row546_valid, tree544_valid, tree548_valid⟩

def tree551 : Tree := .node row551 Tree.empty Tree.empty
theorem tree551_valid : tree551.Valid := ⟨row551_valid, True.intro, True.intro⟩

def tree552 : Tree := .node row552 tree551 Tree.empty
theorem tree552_valid : tree552.Valid := ⟨row552_valid, tree551_valid, True.intro⟩

def tree554 : Tree := .node row554 Tree.empty Tree.empty
theorem tree554_valid : tree554.Valid := ⟨row554_valid, True.intro, True.intro⟩

def tree553 : Tree := .node row553 tree552 tree554
theorem tree553_valid : tree553.Valid := ⟨row553_valid, tree552_valid, tree554_valid⟩

def tree556 : Tree := .node row556 Tree.empty Tree.empty
theorem tree556_valid : tree556.Valid := ⟨row556_valid, True.intro, True.intro⟩

def tree558 : Tree := .node row558 Tree.empty Tree.empty
theorem tree558_valid : tree558.Valid := ⟨row558_valid, True.intro, True.intro⟩

def tree557 : Tree := .node row557 tree556 tree558
theorem tree557_valid : tree557.Valid := ⟨row557_valid, tree556_valid, tree558_valid⟩

def tree555 : Tree := .node row555 tree553 tree557
theorem tree555_valid : tree555.Valid := ⟨row555_valid, tree553_valid, tree557_valid⟩

def tree550 : Tree := .node row550 tree546 tree555
theorem tree550_valid : tree550.Valid := ⟨row550_valid, tree546_valid, tree555_valid⟩

def tree541 : Tree := .node row541 tree532 tree550
theorem tree541_valid : tree541.Valid := ⟨row541_valid, tree532_valid, tree550_valid⟩

def tree560 : Tree := .node row560 Tree.empty Tree.empty
theorem tree560_valid : tree560.Valid := ⟨row560_valid, True.intro, True.intro⟩

def tree561 : Tree := .node row561 tree560 Tree.empty
theorem tree561_valid : tree561.Valid := ⟨row561_valid, tree560_valid, True.intro⟩

def tree563 : Tree := .node row563 Tree.empty Tree.empty
theorem tree563_valid : tree563.Valid := ⟨row563_valid, True.intro, True.intro⟩

def tree562 : Tree := .node row562 tree561 tree563
theorem tree562_valid : tree562.Valid := ⟨row562_valid, tree561_valid, tree563_valid⟩

def tree565 : Tree := .node row565 Tree.empty Tree.empty
theorem tree565_valid : tree565.Valid := ⟨row565_valid, True.intro, True.intro⟩

def tree566 : Tree := .node row566 tree565 Tree.empty
theorem tree566_valid : tree566.Valid := ⟨row566_valid, tree565_valid, True.intro⟩

def tree568 : Tree := .node row568 Tree.empty Tree.empty
theorem tree568_valid : tree568.Valid := ⟨row568_valid, True.intro, True.intro⟩

def tree567 : Tree := .node row567 tree566 tree568
theorem tree567_valid : tree567.Valid := ⟨row567_valid, tree566_valid, tree568_valid⟩

def tree564 : Tree := .node row564 tree562 tree567
theorem tree564_valid : tree564.Valid := ⟨row564_valid, tree562_valid, tree567_valid⟩

def tree570 : Tree := .node row570 Tree.empty Tree.empty
theorem tree570_valid : tree570.Valid := ⟨row570_valid, True.intro, True.intro⟩

def tree571 : Tree := .node row571 tree570 Tree.empty
theorem tree571_valid : tree571.Valid := ⟨row571_valid, tree570_valid, True.intro⟩

def tree573 : Tree := .node row573 Tree.empty Tree.empty
theorem tree573_valid : tree573.Valid := ⟨row573_valid, True.intro, True.intro⟩

def tree572 : Tree := .node row572 tree571 tree573
theorem tree572_valid : tree572.Valid := ⟨row572_valid, tree571_valid, tree573_valid⟩

def tree575 : Tree := .node row575 Tree.empty Tree.empty
theorem tree575_valid : tree575.Valid := ⟨row575_valid, True.intro, True.intro⟩

def tree577 : Tree := .node row577 Tree.empty Tree.empty
theorem tree577_valid : tree577.Valid := ⟨row577_valid, True.intro, True.intro⟩

def tree576 : Tree := .node row576 tree575 tree577
theorem tree576_valid : tree576.Valid := ⟨row576_valid, tree575_valid, tree577_valid⟩

def tree574 : Tree := .node row574 tree572 tree576
theorem tree574_valid : tree574.Valid := ⟨row574_valid, tree572_valid, tree576_valid⟩

def tree569 : Tree := .node row569 tree564 tree574
theorem tree569_valid : tree569.Valid := ⟨row569_valid, tree564_valid, tree574_valid⟩

def tree579 : Tree := .node row579 Tree.empty Tree.empty
theorem tree579_valid : tree579.Valid := ⟨row579_valid, True.intro, True.intro⟩

def tree580 : Tree := .node row580 tree579 Tree.empty
theorem tree580_valid : tree580.Valid := ⟨row580_valid, tree579_valid, True.intro⟩

def tree582 : Tree := .node row582 Tree.empty Tree.empty
theorem tree582_valid : tree582.Valid := ⟨row582_valid, True.intro, True.intro⟩

def tree581 : Tree := .node row581 tree580 tree582
theorem tree581_valid : tree581.Valid := ⟨row581_valid, tree580_valid, tree582_valid⟩

def tree584 : Tree := .node row584 Tree.empty Tree.empty
theorem tree584_valid : tree584.Valid := ⟨row584_valid, True.intro, True.intro⟩

def tree586 : Tree := .node row586 Tree.empty Tree.empty
theorem tree586_valid : tree586.Valid := ⟨row586_valid, True.intro, True.intro⟩

def tree585 : Tree := .node row585 tree584 tree586
theorem tree585_valid : tree585.Valid := ⟨row585_valid, tree584_valid, tree586_valid⟩

def tree583 : Tree := .node row583 tree581 tree585
theorem tree583_valid : tree583.Valid := ⟨row583_valid, tree581_valid, tree585_valid⟩

def tree588 : Tree := .node row588 Tree.empty Tree.empty
theorem tree588_valid : tree588.Valid := ⟨row588_valid, True.intro, True.intro⟩

def tree589 : Tree := .node row589 tree588 Tree.empty
theorem tree589_valid : tree589.Valid := ⟨row589_valid, tree588_valid, True.intro⟩

def tree591 : Tree := .node row591 Tree.empty Tree.empty
theorem tree591_valid : tree591.Valid := ⟨row591_valid, True.intro, True.intro⟩

def tree590 : Tree := .node row590 tree589 tree591
theorem tree590_valid : tree590.Valid := ⟨row590_valid, tree589_valid, tree591_valid⟩

def tree593 : Tree := .node row593 Tree.empty Tree.empty
theorem tree593_valid : tree593.Valid := ⟨row593_valid, True.intro, True.intro⟩

def tree595 : Tree := .node row595 Tree.empty Tree.empty
theorem tree595_valid : tree595.Valid := ⟨row595_valid, True.intro, True.intro⟩

def tree594 : Tree := .node row594 tree593 tree595
theorem tree594_valid : tree594.Valid := ⟨row594_valid, tree593_valid, tree595_valid⟩

def tree592 : Tree := .node row592 tree590 tree594
theorem tree592_valid : tree592.Valid := ⟨row592_valid, tree590_valid, tree594_valid⟩

def tree587 : Tree := .node row587 tree583 tree592
theorem tree587_valid : tree587.Valid := ⟨row587_valid, tree583_valid, tree592_valid⟩

def tree578 : Tree := .node row578 tree569 tree587
theorem tree578_valid : tree578.Valid := ⟨row578_valid, tree569_valid, tree587_valid⟩

def tree559 : Tree := .node row559 tree541 tree578
theorem tree559_valid : tree559.Valid := ⟨row559_valid, tree541_valid, tree578_valid⟩

def tree522 : Tree := .node row522 tree485 tree559
theorem tree522_valid : tree522.Valid := ⟨row522_valid, tree485_valid, tree559_valid⟩

def tree447 : Tree := .node row447 tree373 tree522
theorem tree447_valid : tree447.Valid := ⟨row447_valid, tree373_valid, tree522_valid⟩

def tree298 : Tree := .node row298 tree149 tree447
theorem tree298_valid : tree298.Valid := ⟨row298_valid, tree149_valid, tree447_valid⟩

def oracle (x y : ℕ) : Bool := search x y tree298
theorem oracle_sound (x y : ℕ) : oracle x y = true →
    ∃ w, Admissible w ∧ value w < x ∧ y ≤ score w :=
  search_sound tree298 tree298_valid x y

end A379773.FiniteBank
