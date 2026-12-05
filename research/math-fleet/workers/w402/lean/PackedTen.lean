import PackedRows

namespace W402.Packed10

open SimpleGraph

private def bank0 : Array PackedRow := #[
  ⟨266,4441130951214,160,[1,8,1,1,1,0,13,0,0,7]⟩,
  ⟨201,43084440110,144,[1,8,1,1,0,1,0,0,13,4]⟩,
  ⟨234,17600910811694,65,[0,8,1,7,2,2,0,0,27653,134]⟩,
  ⟨202,17600910746158,144,[1,4,1,1,0,1,0,0,13,465595403]⟩,
  ⟨265,8724701742,34,[1,0,1,1,1,0,7,16,0,4]⟩,
  ⟨168,134767150,24,[1,13,1,0,0,0,25,19,4]⟩,
  ⟨199,549422,18,[1,0,1,1,0,1,0,4]⟩,
  ⟨298,17643861461550,257,[0,2,50,2,1,74,1,1,0,0]⟩,
  ⟨266,17626681592366,640,[26,2,38,2,1,38,4,0,0,0]⟩,
  ⟨265,34495547950,192,[14,2,20,2,1,20,0,0,0,4]⟩,
  ⟨232,135809582,68,[14,7,0,1,2,2,0,0,4]⟩,
  ⟨199,1591854,48,[1,13,1,2098222109,0,0,0,4]⟩,
  ⟨234,154695909934,36,[13,20,0,1,25,0,7,0,2,13]⟩,
  ⟨234,154687521326,33,[0,8,4,1,1,0,1,0,7,2]⟩,
  ⟨41,17248567854,4,[1,0,0,1,7,21521,2098222097,14,2,4]⟩,
  ⟨200,68698670,48,[1,2098222103,1,2098222133,0,0,0,13,4]⟩,
  ⟨167,1589806,80,[1,28,1,58,0,0,0,4]⟩,
  ⟨234,4415298226734,34,[1,0,7,1,94393349,0,8,0,50,50]⟩,
  ⟨234,4415294032430,33,[0,4,1,7,94393355,0,2,0,38,38]⟩,
  ⟨201,17247521326,272,[1,13,1,2098222157,0,21521,0,2,0,4]⟩,
  ⟨202,2216270774830,272,[1,11965591219205,1,2098222163,0,21527,0,13,0,13]⟩,
  ⟨169,17247519278,144,[1,10,1,21593,0,0,21533,0,13,4]⟩,
  ⟨200,67650094,18,[1,0,1,2098222175,0,21539,0,7,4]⟩,
  ⟨167,541230,18,[1,0,1,100,0,0,40,4]⟩,
  ⟨134,16942,40,[1,13,1,0,0,0,4]⟩,
  ⟨133,558,9,[0,7,1,0,0,4]⟩,
  ⟨100,46,5,[0,1,0,0,4]⟩,
  ⟨266,8797235519914,132,[1,2,0,1,2,7,13,0,0,50]⟩,
  ⟨266,8800456745386,144,[2,2,4,7,0,13,1,0,0,44]⟩,
  ⟨298,8839111451050,129,[0,2,26751301643,1,26751301637,1,2,0,1,0]⟩,
  ⟨266,8830521516458,640,[14,2,16,1,10,4,2,0,0,0]⟩,
  ⟨233,34428494250,288,[1,2,1,2,13,0,2,0,0,4]⟩,
  ⟨232,68755882,34,[1,0,1,2,7,0,2,0,4]⟩,
  ⟨266,17269531050,576,[2,1,2,7,20,8,0,14,0,0]⟩,
  ⟨265,17269531050,65,[0,1,2,7,20,8,0,14,0,4]⟩,
  ⟨298,8813345776042,129,[0,2,2,7,1,2,38,0,176,0]⟩,
  ⟨233,17252753834,34,[14,0,1,10,5026897943,0,2,0,74,4]⟩,
  ⟨200,72884650,48,[2,28,2,13,0,0,0,1,4]⟩,
  ⟨298,8796832801194,132,[38,2,0,1,7,8,2,0,74,0]⟩,
  ⟨233,739778986,96,[1,24587,1,19,13,0,0,0,2,4]⟩,
  ⟨234,4398652072362,40,[1,24593,1,0,7,0,27653,0,2,26]⟩,
  ⟨201,605561258,48,[13,24629,7,13,0,0,0,10,1,4]⟩,
  ⟨40,68690346,16,[1,0,12383,106573919,0,7,58,28,4]⟩,
  ⟨167,1581482,72,[1,7,1,0,13,0,0,4]⟩,
  ⟨266,8804852375819,34,[1,0,2,14,2,0,8,2,0,26]⟩,
  ⟨233,8759353643,80,[1,2,19,2,0,26,0,0,2,4]⟩,
  ⟨266,8804718158123,40,[1,2,2,0,14,0,12251019670612997,2,0,74]⟩,
  ⟨233,8625135915,20,[1,2,0,2,0,14,10,0,2,4]⟩,
  ⟨234,4612830011691,18,[1,0,20,38,0,2,8,0,122,26]⟩,
  ⟨298,214783500587,3,[0,0,116011145,14561417,13,25,4,14,26,0]⟩,
  ⟨298,146064023851,66,[4,0,1,2,2,8,0,20,14,0]⟩,
  ⟨41,8625070379,1,[0,0,12437,106573973,21551,1714540925999,22,2,8,4]⟩,
  ⟨266,146072477994,160,[1,2,1,20,7,0,14,0,0,38]⟩,
  ⟨266,146198307114,34,[1,0,1,24502039297554437,7,0,2,2,0,38]⟩,
  ⟨234,146064089386,272,[1,2,10,1,0,7,4,0,0,38]⟩,
  ⟨41,8625135914,64,[22,0,12461,106573997,21575,1714540926023,0,1,2,4]⟩,
  ⟨202,421478801706,48,[1,27653,7,1,0,0,0,68,32,114840653]⟩,
  ⟨298,146600894762,258,[8,0,4,2,2,1,20,38,0,0]⟩,
  ⟨41,9161941290,256,[40,0,12479,106574015,21593,1714540926041,16,2,0,4]⟩,
  ⟨42,8625070378,512,[27695,0,12485,106574021,21599,1714540926047,27671,12251019670612997,27653,0]⟩,
  ⟨41,8625070378,128,[52,0,12491,106574027,21605,1714540926053,28,0,10,4]⟩,
  ⟨168,35135786,72,[1,1714540926059,1,0,13,0,0,7,4]⟩,
  ⟨135,1581354,68,[1,112,0,1,0,13,0,4]⟩,
  ⟨266,8813340600746,65,[0,1,8,103830533,1,2,0,74,0,188]⟩]

private def bank1 : Array PackedRow := #[
  ⟨233,17247578538,33,[0,2,7,8,94393355,0,1,0,32,4]⟩,
  ⟨200,67709354,18,[19,0,1,13,0,21521,0,2,4]⟩,
  ⟨234,17247644074,544,[14,5254696629067781,7,8,94393367,0,2901955607,0,56,0]⟩,
  ⟨233,17247644074,33,[0,5254696629067787,7,8,94393373,0,2901955613,0,56,4]⟩,
  ⟨200,67774890,20,[1,16,0,1,0,21539,0,2901955619,4]⟩,
  ⟨266,8813474752938,65,[0,1,2,103830569,14,7,0,8,0,182]⟩,
  ⟨202,8813340535210,272,[13,24605,24587,13,0,21551,0,4,0,62]⟩,
  ⟨233,17247513002,96,[7,5254696629067811,7,5254696629067793,94393397,0,0,0,32,4]⟩,
  ⟨200,67643818,144,[7,40,22,7,0,21563,0,0,4]⟩,
  ⟨298,4406704153002,65,[0,1,7,116413505,1,2,0,38,38,0]⟩,
  ⟨201,8657641898,18,[19,0,1,19,0,21575,0,2,2,4]⟩,
  ⟨202,8804754792874,272,[2,27653,2,7,0,21581,0,1,0,8]⟩,
  ⟨233,8661770666,34,[7,0,1,4218445847,94393427,0,1,0,2,4]⟩,
  ⟨298,695852343722,10,[14561585,0,1,0,459303953,11765050373,116413529,229662749,6684696605,0]⟩,
  ⟨298,146096529834,3,[0,0,1,4,459303959,11765050379,1,2,2,0]⟩,
  ⟨41,8657576362,16,[1,0,12605,106574141,0,24617,28,16,11714718737,4]⟩,
  ⟨168,67641770,136,[1,46,1,0,13,0,21611,0,4]⟩,
  ⟨266,2204459606314,20,[1,3430440965,0,1,0,106976369,25,2927121521,0,3732427889]⟩,
  ⟨266,2203385930027,80,[1,7,4,1,0,106976375,0,44,0,44]⟩,
  ⟨42,2203385864491,1,[0,0,12629,106574165,24593,5254696629067793,4,28663912416593737733,20164147205,28447950740712486917]⟩,
  ⟨42,2203390058794,128,[4,0,12635,106574171,24599,5254696629067799,2,0,2,1]⟩,
  ⟨42,2203385864490,64,[10,0,12641,106574177,24605,5254696629067805,0,4,21753138788393711621,23517493253]⟩,
  ⟨169,4362608938,136,[1,5254696629067811,1,0,13,0,21647,0,106976399,4]⟩,
  ⟨136,67641642,68,[1,40,0,1,0,13,0,94393493,4]⟩,
  ⟨167,532778,10,[1,0,1,0,7,0,154,4]⟩,
  ⟨134,8490,6,[1,0,0,1,0,7,4]⟩,
  ⟨101,298,5,[0,106574207,0,0,1,4]⟩,
  ⟨68,42,9,[0,388,0,0,4]⟩,
  ⟨298,17643735631410,257,[0,14,7,2,1,14,2,14,0,0]⟩,
  ⟨265,51683804722,192,[13,38,25,1,1,1,0,0,0,4]⟩,
  ⟨298,17626689979954,384,[14,44,1,2,2,38,2,0,0,0]⟩,
  ⟨265,34503935538,132,[1,2,0,14,7,20,10,0,0,4]⟩,
  ⟨298,8847768438326,129,[0,38,848176379927,2,1,26,1,0,1,0]⟩,
  ⟨266,8830588569142,640,[2,26,23391664157,2,1,14,4,0,0,0]⟩,
  ⟨74,8830588569138,9,[0,4,0,0,1,8663081,1,27665,23391664163,848176379939]⟩,
  ⟨233,34495546930,320,[13,26,22,1,1,1,0,0,0,4]⟩,
  ⟨232,135808562,68,[7,14,0,1,1,1,0,0,4]⟩,
  ⟨199,1590834,48,[311046203,1,1,19,0,0,0,4]⟩,
  ⟨266,8813416564402,66,[1,0,7,8,2,14,0,8,0,182]⟩,
  ⟨233,17323542194,68,[11808839,13,0,93223950898187,13,1,0,0,62,4]⟩,
  ⟨298,292193060530,132,[14954573,7,0,119612229964817,7,1,11765050373,0,32,0]⟩,
  ⟨73,17315153586,9,[0,7,0,0,1,8663123,1,10,11714718731,4]⟩,
  ⟨200,135284402,160,[311046233,13,1,13,21533,0,0,0,4]⟩,
  ⟨298,17596616361526,272,[26,8,20,1,0,2,14,38,0,0]⟩,
  ⟨74,17596616361522,9,[0,4,0,0,1,8663141,1,2,14,56]⟩,
  ⟨202,17596616295986,160,[311046251,4,1,13,21551,0,0,0,13,26]⟩,
  ⟨265,4430251570,24,[7,1,1,0,0,106976309,7,14,0,4]⟩,
  ⟨136,135284274,40,[259141751,28,7,0,0,0,21563,19,4]⟩,
  ⟨199,1066546,34,[311046269,0,1,7,64,0,0,4]⟩,
  ⟨166,17970,17,[0,7,8663171,1,0,0,4]⟩,
  ⟨266,34562641714,640,[1,26,44,20,7,14,26,0,0,0]⟩,
  ⟨265,34562641714,130,[1,0,44,20,7,14,26,0,0,4]⟩,
  ⟨232,202903346,96,[361377941,32,1,45631505,25,0,0,0,4]⟩,
  ⟨298,17626681577266,384,[38,26,20,8,2,2,1,0,0,0]⟩,
  ⟨265,34495532850,192,[14,2,20,8,1,14,0,0,0,4]⟩,
  ⟨232,135794482,80,[2,14,1,2,0,16,0,0,4]⟩,
  ⟨266,8797336112690,6,[13381805,0,0,20,20,1,2,2,0,62]⟩,
  ⟨233,1243090482,80,[47204399,1,1,7,0,13,0,0,2,4]⟩,
  ⟨298,1100721163826,24,[59787317,1,1,0,0,7,465595397,62,2,0]⟩,
  ⟨137,1209536050,72,[13,7,24599,0,0,18491,0,10,13,4]⟩,
  ⟨72,135794226,9,[0,1,0,0,28,8663237,1,2,4]⟩,
  ⟨138,17593466881586,72,[864735086663,2,14,0,0,18503,0,1,2,68]⟩,
  ⟨265,1280837170,68,[13381841,2,0,14,14,1,0,465303128141,0,4]⟩,
  ⟨72,207095346,9,[0,14,0,0,2,8663255,452418226259,1254377555,4]⟩]

private def bank2 : Array PackedRow := #[
  ⟨266,172001593138,132,[1,26,0,20,7,20,14,0,0,2]⟩,
  ⟨138,172001592882,72,[13,20,4,0,0,18527,0,7,14,1]⟩,
  ⟨41,34562639410,8,[1,0,8,0,8,24611,7,24593,26,4]⟩,
  ⟨232,202901042,96,[361378031,22,1,45631595,13,0,0,0,4]⟩,
  ⟨138,17601448117814,72,[7,1,1,0,0,18545,0,2,1,26]⟩,
  ⟨298,17601448642354,257,[0,14,471946905719,3458752346480651,2640715695415307,14,2,26,0,0]⟩,
  ⟨234,17601457030706,68,[11809025,1254377597,0,13603731461,26,24593,0,0,459062003837,86]⟩,
  ⟨74,17601448642098,9,[0,16,0,0,10,8663303,1,4,2,471946905731]⟩,
  ⟨266,17600911771186,544,[411709709,4,1,51923081,13,0,213934109,26,0,0]⟩,
  ⟨265,8725726770,34,[411709715,0,1,51923087,7,0,213934115,14,0,4]⟩,
  ⟨168,135792178,65,[0,82,8663321,1,18581,0,0,40,4]⟩,
  ⟨199,1574450,48,[40913051,1,1,39340187,0,0,0,4]⟩,
  ⟨266,8797302097586,12,[13381925,7,0,0,2,1,465101801633,106470435345413,0,44]⟩,
  ⟨233,1209075378,66,[7,0,458659350695,89674763,1,8,0,0,106470435345419,4]⟩,
  ⟨72,135333554,9,[0,7,0,0,7,8663345,1,458659350701,4]⟩,
  ⟨234,4430300978,576,[7,3458699196260357,458659350707,89674775,53693877212183,8,0,0,32,0]⟩,
  ⟨233,4430300978,96,[7,3458699196260363,458659350713,89674781,53693877212189,0,0,0,32,4]⟩,
  ⟨136,135333682,12,[7090499,16,0,0,0,18623,21539,53693877212195,4]⟩,
  ⟨138,8796228355638,264,[1713266711,24599,24581,0,0,18629,21545,2,0,32]⟩,
  ⟨74,8800523322930,9,[0,4,0,0,24587,8663375,1,458659350731,2,119664574878767]⟩,
  ⟨233,4430300722,80,[7,3458699196260387,458659350737,89674805,0,3458699196260369,0,0,20,4]⟩,
  ⟨136,135333426,136,[7,40,22,0,0,18647,21563,0,4]⟩,
  ⟨266,8813441716018,68,[1,14,0,102257729,7,26,0,26,0,74]⟩,
  ⟨233,17348693810,80,[47204579,13,1,89674823,0,94393415,0,0,74,4]⟩,
  ⟨298,1116826767154,144,[59787497,7,1,1,0,119559245,11765050373,0,38,0]⟩,
  ⟨137,17315139378,12,[7090547,13,0,0,0,18671,21587,10,11714718731,4]⟩,
  ⟨170,154787645234,65,[0,27653,8663417,437668085,18677,0,0,94393433,26,56]⟩,
  ⟨138,154754090802,12,[7090559,13,0,0,0,18683,21599,4,23391664133,7]⟩,
  ⟨41,17315137330,8,[1,0,1,0,1,16,24617,8,8,4]⟩,
  ⟨234,1116860319282,80,[47204615,1,1,89674859,0,94393451,0,0,26,32]⟩,
  ⟨137,17348691506,136,[13,8,10,0,0,18701,21617,0,7,4]⟩,
  ⟨298,1116826764850,24,[59787539,1,1,0,0,119559287,11765050373,8,8,0]⟩,
  ⟨137,17315137074,10,[7,0,22,0,0,18713,21629,10,11714718731,4]⟩,
  ⟨200,135267890,160,[311046563,70,1,39340319,21635,0,0,0,4]⟩,
  ⟨199,1050162,34,[311046569,0,1,39340325,136,0,0,4]⟩,
  ⟨166,1586,3,[0,0,8663471,1,298,0,4]⟩,
  ⟨5,562,4,[0,1,0,12725,1,4]⟩,
  ⟨298,4408985789219,320,[32,8,1,1,8,7,0,38,0,0]⟩,
  ⟨298,4441198043939,65,[0,8,1,1,27988697113982981,7,0,14,26,0]⟩,
  ⟨266,4406838305571,544,[32,8,1,10,1,0,7,4,0,0]⟩,
  ⟨201,8791794467,144,[1,32,1,1,0,13,0,0,7,4]⟩,
  ⟨168,201859875,136,[1,20,1,0,1,0,13,0,4]⟩,
  ⟨298,8813357312803,129,[0,7,1,2,232808453,8,7439671301,0,68,0]⟩,
  ⟨233,17264290595,40,[10191780905,25,1,0,1,0,24587,0,6634364939,4]⟩,
  ⟨298,8813344729891,132,[16841849903,1,0,8,232808465,8,2,0,74,0]⟩,
  ⟨234,8813340535587,544,[10191780917,4,13,27659,13,0,24599,0,74,0]⟩,
  ⟨233,17247513379,34,[10191780923,0,7,16,7,0,24605,0,38,4]⟩,
  ⟨202,2216270766883,272,[1,12252722144504837,1,1,0,13,0,24611,0,239099939]⟩,
  ⟨169,17247511331,136,[1,10,1,0,1,0,13,0,213934121,4]⟩,
  ⟨200,67642147,18,[1,0,1,1,0,7,0,46,4]⟩,
  ⟨167,533283,10,[1,0,1,0,1,0,7,4]⟩,
  ⟨134,8995,12,[7090703,316947545,0,0,0,13,4]⟩,
  ⟨266,17247592999,576,[630340703,8,1,7,2,2,0,26,0,0]⟩,
  ⟨265,17247592999,66,[630340709,0,1,7,2,2,0,26,0,4]⟩,
  ⟨200,67723815,18,[1,0,19676267,13,0,7,0,2,4]⟩,
  ⟨298,8813342630439,144,[465187367,1,1,7,0,677513938967,2,0,38,0]⟩,
  ⟨233,17249624615,33,[0,5131561623563,9889791095,13940705309,651542808605,0,26,0,50,4]⟩,
  ⟨234,13211387060775,544,[27653,5131561623569,1,1,1,0,13,0,7,0]⟩,
  ⟨202,8813340549671,272,[485252147997707,24599,1,1,0,1,0,13,0,4]⟩,
  ⟨233,17247527463,288,[16,5131561623581,1,1,1,0,7,0,0,4]⟩,
  ⟨200,67658279,17,[0,34,1,1,0,1,0,7,4]⟩,
  ⟨167,549415,24,[437667899,1,841500731,0,0,0,13,4]⟩,
  ⟨134,25127,40,[13921830977,1,64,0,0,0,4]⟩,
  ⟨298,2216337498787,33,[0,7,1,1,1,0,14,32,32,0]⟩]

private def bank3 : Array PackedRow := #[
  ⟨169,17314243235,24,[437667917,13,841500749,0,0,0,1,14,14,4]⟩,
  ⟨266,17351991843,576,[1,38,46751041619,2,8,2,0,8660727278889989,0,0]⟩,
  ⟨169,17351991843,24,[437667929,6698855435,841500761,0,0,0,1,13,50,4]⟩,
  ⟨234,163376685603,80,[26,27653,52992165983,1,0,1,0,0,13,14]⟩,
  ⟨170,154786751011,24,[437667941,6698855447,841500773,0,0,0,1,13,4,20]⟩,
  ⟨41,17347797539,1,[0,0,18473,15557,28,6698855453,725892293,16,26,4]⟩,
  ⟨170,1116825870883,24,[437667953,6698855459,841500785,0,0,0,1,6698855429,11963925556229,13]⟩,
  ⟨137,17314243107,40,[13921831031,40,18551,0,0,0,1,10,11714718731,4]⟩,
  ⟨200,134373923,132,[10236557,725892311,0,847792253,13,13,0,0,4]⟩,
  ⟨199,156195,6,[10236563,0,0,847792259,7,7,0,4]⟩,
  ⟨70,25123,9,[0,70,0,0,136,841500809,4]⟩,
  ⟨266,2203385897507,18,[7,0,1,53495813,0,1,670863870095,20,0,20]⟩,
  ⟨266,2203385930279,80,[20164147205,7,1,53495819,0,1,0,44,0,44]⟩,
  ⟨234,19812885996071,96,[27992102061766667,27992102061766661,1,1445480465,1,0,0,0,13,19]⟩,
  ⟨266,2220699951655,80,[20164147217,20164147211,1262241815,53495831,0,1,0,13,0,4]⟩,
  ⟨202,2220565733927,272,[22,16,1652312093,40912925,0,1,0,4,0,23517493253]⟩,
  ⟨234,6601432375847,288,[27992102061766685,27992102061766679,1,1445480483,1,0,7,0,0,27992102061766661]⟩,
  ⟨202,2203385864743,144,[34,28,1,40912937,0,1,0,0,10,4]⟩,
  ⟨169,4362609191,136,[1,1,841500857,0,18479,0,13,0,13,4]⟩,
  ⟨136,67641895,72,[1,1,18623,0,0,18485,0,13,4]⟩,
  ⟨266,1135012751907,132,[13382357,732183839,0,860375237,13,46159644731,2,0,0,2]⟩,
  ⟨170,1135012749859,136,[1,4,841500875,0,18497,0,13,0,46159644737,13]⟩,
  ⟨137,35501122083,72,[1,14,18641,0,0,18503,0,13,1,4]⟩,
  ⟨266,17593327428131,516,[13382375,933510449,0,860375255,13,13,10263099632645,27653,0,0]⟩,
  ⟨265,1141383715,68,[13382381,1,0,860375261,7,7,0,10,0,4]⟩,
  ⟨72,67641891,9,[0,34,0,0,18659,841500899,7,19,4]⟩,
  ⟨167,533027,10,[1,0,841500905,0,18527,0,7,4]⟩,
  ⟨134,8739,10,[1,0,238,0,0,100,4]⟩,
  ⟨234,138444802,66,[362951429,0,628374863,10389962063,724712783,16832413007,0,0,26496089423,29717314895]⟩,
  ⟨202,17600780755494,17,[0,1,9886645589,1,0,7,0,4,19,14]⟩,
  ⟨265,8594711078,33,[0,14,1,1,1,0,7,20,0,4]⟩,
  ⟨168,4776486,24,[1,1,7,0,0,0,13,14,4]⟩,
  ⟨39,582182,4,[18461,0,0,15719,10087972199,7,1,4]⟩,
  ⟨266,154644572706,192,[413283107,23391664157,1,7,8,14,0,0,0,26]⟩,
  ⟨234,154627795490,260,[11809577,7053146147,0,4,7,7,1,0,0,26]⟩,
  ⟨41,17188842018,32,[18479,0,21521,15737,10087972217,0,864983602193,14,8,4]⟩,
  ⟨42,17188839970,512,[18485,0,21527,10367824048060463,435386087471,27653,864983602199,7053146159,23391664175,0]⟩,
  ⟨169,17188839970,24,[1,10,7,0,0,0,13,1,19,4]⟩,
  ⟨200,8970786,17,[0,864983602211,10236737,1,0,7,0,1,4]⟩,
  ⟨71,582178,9,[0,40,0,0,1,7,10236743,4]⟩,
  ⟨266,8822031167522,96,[413283149,23391664199,1,102257669,14,0,0,14,0,2]⟩,
  ⟨266,8804851298850,34,[1,0,1,8,8,0,4,8,0,50]⟩,
  ⟨233,8758276642,80,[362951513,724712867,1,91247633,0,1,0,0,14,4]⟩,
  ⟨266,8804721275426,96,[1,26,1,1,7,0,0,8,0,26]⟩,
  ⟨234,8804717081122,528,[13,4,1,91247645,0,1,27659,0,14,0]⟩,
  ⟨233,8624058914,18,[7,0,1,91247651,0,1,16,0,8,4]⟩,
  ⟨168,34124322,12,[8663921,320093627,0,0,21545,0,1,19,4]⟩,
  ⟨234,8624056866,528,[7,8,1,91247663,0,1,4280754351267845,0,8,0]⟩,
  ⟨170,8804717077026,264,[1,4,24587,0,21557,0,13,13,0,2]⟩,
  ⟨233,8624054818,18,[7,0,1,91247675,0,1,4280754351267857,0,8,4]⟩,
  ⟨168,34120226,10,[1,0,22,0,21569,0,7,7,4]⟩,
  ⟨135,565794,72,[309474191,10087972313,7,0,0,70,0,4]⟩,
  ⟨138,171966575138,136,[1,7,41529136133,0,0,1,21509,0,38,14]⟩,
  ⟨41,34527621666,64,[18587,0,1,15845,7,320093669,0,724712933,2,4]⟩,
  ⟨298,309405524514,260,[14955425,868449528477851,0,456158213,7,14,1,28156416906257,0,0]⟩,
  ⟨73,34527617570,9,[0,1,0,0,41529136151,10,725892593,1,28143532004375,4]⟩,
  ⟨232,167879202,80,[94393373,724712951,1,1703433245,0,1,0,0,4]⟩,
  ⟨138,8830587085602,12,[7091123,429547823462573,0,0,0,13,21539,24581,83858055173,84663361541]⟩,
  ⟨74,8830587085346,9,[0,1,0,0,4,13392967685,725892611,1,30205116306473,29805684347945]⟩,
  ⟨233,34494063138,320,[362951615,26496089609,1,1703433263,24593,3351797777,0,0,0,4]⟩,
  ⟨232,134324770,66,[362951621,0,1,1703433269,22,3351797783,0,0,4]⟩,
  ⟨298,326585328162,12,[14955467,868449528477893,0,0,7,2,1,28156416906299,29393770140731,0]⟩,
  ⟨73,51707421218,9,[0,81026074435595,0,0,41529136193,14,10236881,54854440001,28143532004417,4]⟩,
  ⟨74,8813440705058,9,[0,81051844239377,0,0,41529136199,8606352991742981,10236887,1,1,28156416906311]⟩]

private def bank4 : Array PackedRow := #[
  ⟨233,17347682850,80,[94393421,724712999,1,1703433293,0,1,0,0,10,4]⟩,
  ⟨266,8847766888994,192,[413283299,23391664349,30205116306515,1716016211,11714718725,11963925556229,0,0,0,13]⟩,
  ⟨233,51673866786,320,[362951657,26496089651,1,1703433305,10,6698855435,0,0,0,4]⟩,
  ⟨266,8813407150626,68,[413283311,23391664361,0,1716016223,11714718737,11963925556241,0,27653,0,7]⟩,
  ⟨233,17314128418,66,[362951669,0,1,1703433317,22,6698855447,0,0,10,4]⟩,
  ⟨200,134259234,129,[0,52,10236923,1,21611,1678267499,0,0,4]⟩,
  ⟨199,41506,3,[0,0,10236929,1,112,1678267505,0,4]⟩,
  ⟨6,8738,4,[0,262,0,13319,1,1,4]⟩,
  ⟨101,546,20,[13325,598,0,0,0,4]⟩,
  ⟨100,34,6,[1042,0,0,0,4]⟩,
  ⟨67,2,3,[0,0,0,4]⟩,
  ⟨2,0,2,[0,0,4]⟩]

private def raw (i : ℕ) : PackedRow :=
  let k := i / 64
  (if k < 2 then (if k < 1 then bank0 else bank1) else (if k < 3 then bank2 else (if k < 4 then bank3 else bank4)))[i % 64]?.getD default

private def db (i : ℕ) : SearchRow := unpackRow 9 i (raw i)

private theorem join {P : ℕ → Prop} {offset left right : ℕ}
    (a : ∀ j : Fin left, P (offset+j.val))
    (b : ∀ j : Fin right, P ((offset+left)+j.val)) :
    ∀ j : Fin (left+right), P (offset+j.val) := by
  intro j
  by_cases low : j.val < left
  · exact a ⟨j.val,low⟩
  · have inside : j.val-left < right := by have := j.isLt; omega
    have step := b ⟨j.val-left,inside⟩
    change P ((offset+left)+(j.val-left)) at step
    rwa [show (offset+left)+(j.val-left) = offset+j.val by omega] at step

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h5 : ∀ j : Fin 8, rowValid db 10 (0+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h6 : ∀ j : Fin 8, rowValid db 10 (8+j.val) = true :=
  by decide +kernel

private theorem h4 : ∀ j : Fin 16, rowValid db 10 (0+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 0) (left := 8) (right := 8) h5 h6

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h8 : ∀ j : Fin 8, rowValid db 10 (16+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h10 : ∀ j : Fin 4, rowValid db 10 (24+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h11 : ∀ j : Fin 5, rowValid db 10 (28+j.val) = true :=
  by decide +kernel

private theorem h9 : ∀ j : Fin 9, rowValid db 10 (24+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 24) (left := 4) (right := 5) h10 h11

private theorem h7 : ∀ j : Fin 17, rowValid db 10 (16+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 16) (left := 8) (right := 9) h8 h9

private theorem h3 : ∀ j : Fin 33, rowValid db 10 (0+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 0) (left := 16) (right := 17) h4 h7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h14 : ∀ j : Fin 8, rowValid db 10 (33+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h16 : ∀ j : Fin 4, rowValid db 10 (41+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h17 : ∀ j : Fin 5, rowValid db 10 (45+j.val) = true :=
  by decide +kernel

private theorem h15 : ∀ j : Fin 9, rowValid db 10 (41+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 41) (left := 4) (right := 5) h16 h17

private theorem h13 : ∀ j : Fin 17, rowValid db 10 (33+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 33) (left := 8) (right := 9) h14 h15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h19 : ∀ j : Fin 8, rowValid db 10 (50+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h21 : ∀ j : Fin 4, rowValid db 10 (58+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h22 : ∀ j : Fin 5, rowValid db 10 (62+j.val) = true :=
  by decide +kernel

private theorem h20 : ∀ j : Fin 9, rowValid db 10 (58+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 58) (left := 4) (right := 5) h21 h22

private theorem h18 : ∀ j : Fin 17, rowValid db 10 (50+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 50) (left := 8) (right := 9) h19 h20

private theorem h12 : ∀ j : Fin 34, rowValid db 10 (33+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 33) (left := 17) (right := 17) h13 h18

private theorem h2 : ∀ j : Fin 67, rowValid db 10 (0+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 0) (left := 33) (right := 34) h3 h12

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h26 : ∀ j : Fin 8, rowValid db 10 (67+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h27 : ∀ j : Fin 8, rowValid db 10 (75+j.val) = true :=
  by decide +kernel

private theorem h25 : ∀ j : Fin 16, rowValid db 10 (67+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 67) (left := 8) (right := 8) h26 h27

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h29 : ∀ j : Fin 8, rowValid db 10 (83+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h31 : ∀ j : Fin 4, rowValid db 10 (91+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h32 : ∀ j : Fin 5, rowValid db 10 (95+j.val) = true :=
  by decide +kernel

private theorem h30 : ∀ j : Fin 9, rowValid db 10 (91+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 91) (left := 4) (right := 5) h31 h32

private theorem h28 : ∀ j : Fin 17, rowValid db 10 (83+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 83) (left := 8) (right := 9) h29 h30

private theorem h24 : ∀ j : Fin 33, rowValid db 10 (67+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 67) (left := 16) (right := 17) h25 h28

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h35 : ∀ j : Fin 8, rowValid db 10 (100+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h37 : ∀ j : Fin 4, rowValid db 10 (108+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h38 : ∀ j : Fin 5, rowValid db 10 (112+j.val) = true :=
  by decide +kernel

private theorem h36 : ∀ j : Fin 9, rowValid db 10 (108+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 108) (left := 4) (right := 5) h37 h38

private theorem h34 : ∀ j : Fin 17, rowValid db 10 (100+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 100) (left := 8) (right := 9) h35 h36

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h40 : ∀ j : Fin 8, rowValid db 10 (117+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h42 : ∀ j : Fin 4, rowValid db 10 (125+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h43 : ∀ j : Fin 5, rowValid db 10 (129+j.val) = true :=
  by decide +kernel

private theorem h41 : ∀ j : Fin 9, rowValid db 10 (125+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 125) (left := 4) (right := 5) h42 h43

private theorem h39 : ∀ j : Fin 17, rowValid db 10 (117+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 117) (left := 8) (right := 9) h40 h41

private theorem h33 : ∀ j : Fin 34, rowValid db 10 (100+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 100) (left := 17) (right := 17) h34 h39

private theorem h23 : ∀ j : Fin 67, rowValid db 10 (67+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 67) (left := 33) (right := 34) h24 h33

private theorem h1 : ∀ j : Fin 134, rowValid db 10 (0+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 0) (left := 67) (right := 67) h2 h23

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h48 : ∀ j : Fin 8, rowValid db 10 (134+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h49 : ∀ j : Fin 8, rowValid db 10 (142+j.val) = true :=
  by decide +kernel

private theorem h47 : ∀ j : Fin 16, rowValid db 10 (134+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 134) (left := 8) (right := 8) h48 h49

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h51 : ∀ j : Fin 8, rowValid db 10 (150+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h53 : ∀ j : Fin 4, rowValid db 10 (158+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h54 : ∀ j : Fin 5, rowValid db 10 (162+j.val) = true :=
  by decide +kernel

private theorem h52 : ∀ j : Fin 9, rowValid db 10 (158+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 158) (left := 4) (right := 5) h53 h54

private theorem h50 : ∀ j : Fin 17, rowValid db 10 (150+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 150) (left := 8) (right := 9) h51 h52

private theorem h46 : ∀ j : Fin 33, rowValid db 10 (134+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 134) (left := 16) (right := 17) h47 h50

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h57 : ∀ j : Fin 8, rowValid db 10 (167+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h59 : ∀ j : Fin 4, rowValid db 10 (175+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h60 : ∀ j : Fin 5, rowValid db 10 (179+j.val) = true :=
  by decide +kernel

private theorem h58 : ∀ j : Fin 9, rowValid db 10 (175+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 175) (left := 4) (right := 5) h59 h60

private theorem h56 : ∀ j : Fin 17, rowValid db 10 (167+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 167) (left := 8) (right := 9) h57 h58

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h62 : ∀ j : Fin 8, rowValid db 10 (184+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h64 : ∀ j : Fin 4, rowValid db 10 (192+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h65 : ∀ j : Fin 5, rowValid db 10 (196+j.val) = true :=
  by decide +kernel

private theorem h63 : ∀ j : Fin 9, rowValid db 10 (192+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 192) (left := 4) (right := 5) h64 h65

private theorem h61 : ∀ j : Fin 17, rowValid db 10 (184+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 184) (left := 8) (right := 9) h62 h63

private theorem h55 : ∀ j : Fin 34, rowValid db 10 (167+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 167) (left := 17) (right := 17) h56 h61

private theorem h45 : ∀ j : Fin 67, rowValid db 10 (134+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 134) (left := 33) (right := 34) h46 h55

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h69 : ∀ j : Fin 8, rowValid db 10 (201+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h70 : ∀ j : Fin 8, rowValid db 10 (209+j.val) = true :=
  by decide +kernel

private theorem h68 : ∀ j : Fin 16, rowValid db 10 (201+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 201) (left := 8) (right := 8) h69 h70

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h72 : ∀ j : Fin 8, rowValid db 10 (217+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h74 : ∀ j : Fin 4, rowValid db 10 (225+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h75 : ∀ j : Fin 5, rowValid db 10 (229+j.val) = true :=
  by decide +kernel

private theorem h73 : ∀ j : Fin 9, rowValid db 10 (225+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 225) (left := 4) (right := 5) h74 h75

private theorem h71 : ∀ j : Fin 17, rowValid db 10 (217+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 217) (left := 8) (right := 9) h72 h73

private theorem h67 : ∀ j : Fin 33, rowValid db 10 (201+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 201) (left := 16) (right := 17) h68 h71

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h78 : ∀ j : Fin 8, rowValid db 10 (234+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h80 : ∀ j : Fin 4, rowValid db 10 (242+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h81 : ∀ j : Fin 5, rowValid db 10 (246+j.val) = true :=
  by decide +kernel

private theorem h79 : ∀ j : Fin 9, rowValid db 10 (242+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 242) (left := 4) (right := 5) h80 h81

private theorem h77 : ∀ j : Fin 17, rowValid db 10 (234+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 234) (left := 8) (right := 9) h78 h79

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h83 : ∀ j : Fin 8, rowValid db 10 (251+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h85 : ∀ j : Fin 4, rowValid db 10 (259+j.val) = true :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem h86 : ∀ j : Fin 5, rowValid db 10 (263+j.val) = true :=
  by decide +kernel

private theorem h84 : ∀ j : Fin 9, rowValid db 10 (259+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 259) (left := 4) (right := 5) h85 h86

private theorem h82 : ∀ j : Fin 17, rowValid db 10 (251+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 251) (left := 8) (right := 9) h83 h84

private theorem h76 : ∀ j : Fin 34, rowValid db 10 (234+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 234) (left := 17) (right := 17) h77 h82

private theorem h66 : ∀ j : Fin 67, rowValid db 10 (201+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 201) (left := 33) (right := 34) h67 h76

private theorem h44 : ∀ j : Fin 134, rowValid db 10 (134+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 134) (left := 67) (right := 67) h45 h66

private theorem h0 : ∀ j : Fin 268, rowValid db 10 (0+j.val) = true :=
  join (P := fun i => rowValid db 10 i = true) (offset := 0) (left := 134) (right := 134) h1 h44

private theorem verified (i : Fin 268) : rowValid db 10 i = true := by
  simpa using h0 i

theorem complete {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset V) (many : 3 ≤ Fintype.card V)
    (cap : Fintype.card V ≤ 10) (few : M.card ≤ 2) (floor : ∀ x, 2 ≤ G.degree x)
    (ordinary : ∀ x ∉ M, 3 ≤ G.degree x) : Dyadic G :=
  conclude G M many cap few floor ordinary db 268 267 (by decide) rfl rfl verified

end W402.Packed10
