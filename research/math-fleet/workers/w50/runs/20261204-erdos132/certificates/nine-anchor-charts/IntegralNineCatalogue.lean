import IntegralChartPage00
import IntegralChartPage01
import IntegralChartPage02
import IntegralChartPage03
import IntegralChartPage04
import IntegralChartPage05
import IntegralChartPage06
import IntegralChartPage07
import IntegralChartPage08
import IntegralChartPage09
import IntegralChartPage10
import IntegralChartPage11
import IntegralChartPage12
import IntegralChartPage13
import IntegralChartPage14
import IntegralChartPage15
import IntegralChartPage16
import IntegralChartPage17
import IntegralChartPage18
import IntegralChartPage19
import IntegralChartPage20
import IntegralChartPage21
import IntegralChartPage22
import IntegralChartPage23
import IntegralChartPage24
import IntegralChartPage25
import IntegralChartPage26
import IntegralChartPage27
import IntegralChartPage28
import IntegralChartPage29
import IntegralChartPage30
import IntegralChartPage31
import IntegralChartPage32
import IntegralChartPage33
import IntegralChartPage34
import IntegralChartPage35
import IntegralChartPage36
import IntegralChartPage37
import IntegralChartPage38
import IntegralChartPage39
import IntegralChartPage40
import IntegralChartPage41
import IntegralChartPage42
import IntegralChartPage43
import IntegralChartPage44
import IntegralChartPage45
import IntegralChartPage46
import IntegralChartPage47
import IntegralChartPage48
import IntegralChartPage49
import IntegralChartPage50
import IntegralChartPage51
import IntegralChartPage52
import IntegralChartPage53
import IntegralChartPage54
import IntegralChartPage55
import IntegralChartPage56
import IntegralChartPage57
import IntegralChartPage58
import IntegralChartPage59
import IntegralChartPage60
import IntegralChartPage61
import IntegralChartPage62
import IntegralChartPage63
import IntegralChartPage64
import IntegralChartPage65
import IntegralChartPage66
import IntegralChartPage67
import IntegralChartPage68
import IntegralChartPage69
import IntegralChartPage70
import IntegralChartPage71
import IntegralChartPage72
import IntegralChartPage73
import IntegralChartPage74
import IntegralChartPage75
import IntegralChartPage76
import IntegralChartPage77
import IntegralChartPage78
import IntegralChartPage79
import IntegralChartPage80
import IntegralChartPage81
import IntegralChartPage82
import IntegralChartPage83
import IntegralChartPage84
import IntegralChartPage85
import IntegralChartPage86
import IntegralChartPage87
import IntegralChartPage88
import IntegralChartPage89
import IntegralChartPage90
import IntegralChartPage91
import IntegralChartPage92
import IntegralChartPage93

namespace Erdos132.IntegralAnchor.Catalogue

structure Checked where
  id : Nat
  datum : Datum
  accepted : (datum.frame && datum.enumeration && datum.histograms) = true

def rows : Array Checked := #[
  ⟨1,Page00.row1,Page00.row1_checked⟩,
  ⟨2,Page00.row2,Page00.row2_checked⟩,
  ⟨3,Page00.row3,Page00.row3_checked⟩,
  ⟨4,Page00.row4,Page00.row4_checked⟩,
  ⟨5,Page00.row5,Page00.row5_checked⟩,
  ⟨6,Page01.row6,Page01.row6_checked⟩,
  ⟨7,Page01.row7,Page01.row7_checked⟩,
  ⟨13,Page01.row13,Page01.row13_checked⟩,
  ⟨15,Page01.row15,Page01.row15_checked⟩,
  ⟨16,Page01.row16,Page01.row16_checked⟩,
  ⟨19,Page02.row19,Page02.row19_checked⟩,
  ⟨20,Page02.row20,Page02.row20_checked⟩,
  ⟨21,Page02.row21,Page02.row21_checked⟩,
  ⟨22,Page02.row22,Page02.row22_checked⟩,
  ⟨24,Page02.row24,Page02.row24_checked⟩,
  ⟨25,Page03.row25,Page03.row25_checked⟩,
  ⟨27,Page03.row27,Page03.row27_checked⟩,
  ⟨28,Page03.row28,Page03.row28_checked⟩,
  ⟨29,Page03.row29,Page03.row29_checked⟩,
  ⟨30,Page03.row30,Page03.row30_checked⟩,
  ⟨35,Page04.row35,Page04.row35_checked⟩,
  ⟨36,Page04.row36,Page04.row36_checked⟩,
  ⟨40,Page04.row40,Page04.row40_checked⟩,
  ⟨42,Page04.row42,Page04.row42_checked⟩,
  ⟨44,Page04.row44,Page04.row44_checked⟩,
  ⟨50,Page05.row50,Page05.row50_checked⟩,
  ⟨53,Page05.row53,Page05.row53_checked⟩,
  ⟨54,Page05.row54,Page05.row54_checked⟩,
  ⟨55,Page05.row55,Page05.row55_checked⟩,
  ⟨56,Page05.row56,Page05.row56_checked⟩,
  ⟨58,Page06.row58,Page06.row58_checked⟩,
  ⟨59,Page06.row59,Page06.row59_checked⟩,
  ⟨60,Page06.row60,Page06.row60_checked⟩,
  ⟨63,Page06.row63,Page06.row63_checked⟩,
  ⟨64,Page06.row64,Page06.row64_checked⟩,
  ⟨65,Page07.row65,Page07.row65_checked⟩,
  ⟨67,Page07.row67,Page07.row67_checked⟩,
  ⟨71,Page07.row71,Page07.row71_checked⟩,
  ⟨72,Page07.row72,Page07.row72_checked⟩,
  ⟨74,Page07.row74,Page07.row74_checked⟩,
  ⟨75,Page08.row75,Page08.row75_checked⟩,
  ⟨76,Page08.row76,Page08.row76_checked⟩,
  ⟨77,Page08.row77,Page08.row77_checked⟩,
  ⟨78,Page08.row78,Page08.row78_checked⟩,
  ⟨81,Page08.row81,Page08.row81_checked⟩,
  ⟨82,Page09.row82,Page09.row82_checked⟩,
  ⟨84,Page09.row84,Page09.row84_checked⟩,
  ⟨85,Page09.row85,Page09.row85_checked⟩,
  ⟨86,Page09.row86,Page09.row86_checked⟩,
  ⟨88,Page09.row88,Page09.row88_checked⟩,
  ⟨89,Page10.row89,Page10.row89_checked⟩,
  ⟨90,Page10.row90,Page10.row90_checked⟩,
  ⟨94,Page10.row94,Page10.row94_checked⟩,
  ⟨95,Page10.row95,Page10.row95_checked⟩,
  ⟨99,Page10.row99,Page10.row99_checked⟩,
  ⟨100,Page11.row100,Page11.row100_checked⟩,
  ⟨101,Page11.row101,Page11.row101_checked⟩,
  ⟨104,Page11.row104,Page11.row104_checked⟩,
  ⟨105,Page11.row105,Page11.row105_checked⟩,
  ⟨106,Page11.row106,Page11.row106_checked⟩,
  ⟨107,Page12.row107,Page12.row107_checked⟩,
  ⟨108,Page12.row108,Page12.row108_checked⟩,
  ⟨112,Page12.row112,Page12.row112_checked⟩,
  ⟨115,Page12.row115,Page12.row115_checked⟩,
  ⟨116,Page12.row116,Page12.row116_checked⟩,
  ⟨118,Page13.row118,Page13.row118_checked⟩,
  ⟨119,Page13.row119,Page13.row119_checked⟩,
  ⟨120,Page13.row120,Page13.row120_checked⟩,
  ⟨121,Page13.row121,Page13.row121_checked⟩,
  ⟨122,Page13.row122,Page13.row122_checked⟩,
  ⟨125,Page14.row125,Page14.row125_checked⟩,
  ⟨127,Page14.row127,Page14.row127_checked⟩,
  ⟨128,Page14.row128,Page14.row128_checked⟩,
  ⟨129,Page14.row129,Page14.row129_checked⟩,
  ⟨130,Page14.row130,Page14.row130_checked⟩,
  ⟨131,Page15.row131,Page15.row131_checked⟩,
  ⟨132,Page15.row132,Page15.row132_checked⟩,
  ⟨134,Page15.row134,Page15.row134_checked⟩,
  ⟨135,Page15.row135,Page15.row135_checked⟩,
  ⟨137,Page15.row137,Page15.row137_checked⟩,
  ⟨138,Page16.row138,Page16.row138_checked⟩,
  ⟨139,Page16.row139,Page16.row139_checked⟩,
  ⟨140,Page16.row140,Page16.row140_checked⟩,
  ⟨141,Page16.row141,Page16.row141_checked⟩,
  ⟨142,Page16.row142,Page16.row142_checked⟩,
  ⟨145,Page17.row145,Page17.row145_checked⟩,
  ⟨146,Page17.row146,Page17.row146_checked⟩,
  ⟨147,Page17.row147,Page17.row147_checked⟩,
  ⟨148,Page17.row148,Page17.row148_checked⟩,
  ⟨149,Page17.row149,Page17.row149_checked⟩,
  ⟨150,Page18.row150,Page18.row150_checked⟩,
  ⟨151,Page18.row151,Page18.row151_checked⟩,
  ⟨152,Page18.row152,Page18.row152_checked⟩,
  ⟨153,Page18.row153,Page18.row153_checked⟩,
  ⟨154,Page18.row154,Page18.row154_checked⟩,
  ⟨155,Page19.row155,Page19.row155_checked⟩,
  ⟨156,Page19.row156,Page19.row156_checked⟩,
  ⟨158,Page19.row158,Page19.row158_checked⟩,
  ⟨160,Page19.row160,Page19.row160_checked⟩,
  ⟨161,Page19.row161,Page19.row161_checked⟩,
  ⟨163,Page20.row163,Page20.row163_checked⟩,
  ⟨164,Page20.row164,Page20.row164_checked⟩,
  ⟨165,Page20.row165,Page20.row165_checked⟩,
  ⟨166,Page20.row166,Page20.row166_checked⟩,
  ⟨167,Page20.row167,Page20.row167_checked⟩,
  ⟨168,Page21.row168,Page21.row168_checked⟩,
  ⟨169,Page21.row169,Page21.row169_checked⟩,
  ⟨170,Page21.row170,Page21.row170_checked⟩,
  ⟨172,Page21.row172,Page21.row172_checked⟩,
  ⟨173,Page21.row173,Page21.row173_checked⟩,
  ⟨174,Page22.row174,Page22.row174_checked⟩,
  ⟨175,Page22.row175,Page22.row175_checked⟩,
  ⟨176,Page22.row176,Page22.row176_checked⟩,
  ⟨177,Page22.row177,Page22.row177_checked⟩,
  ⟨182,Page22.row182,Page22.row182_checked⟩,
  ⟨184,Page23.row184,Page23.row184_checked⟩,
  ⟨185,Page23.row185,Page23.row185_checked⟩,
  ⟨186,Page23.row186,Page23.row186_checked⟩,
  ⟨187,Page23.row187,Page23.row187_checked⟩,
  ⟨189,Page23.row189,Page23.row189_checked⟩,
  ⟨190,Page24.row190,Page24.row190_checked⟩,
  ⟨191,Page24.row191,Page24.row191_checked⟩,
  ⟨192,Page24.row192,Page24.row192_checked⟩,
  ⟨193,Page24.row193,Page24.row193_checked⟩,
  ⟨194,Page24.row194,Page24.row194_checked⟩,
  ⟨195,Page25.row195,Page25.row195_checked⟩,
  ⟨196,Page25.row196,Page25.row196_checked⟩,
  ⟨197,Page25.row197,Page25.row197_checked⟩,
  ⟨198,Page25.row198,Page25.row198_checked⟩,
  ⟨199,Page25.row199,Page25.row199_checked⟩,
  ⟨200,Page26.row200,Page26.row200_checked⟩,
  ⟨201,Page26.row201,Page26.row201_checked⟩,
  ⟨202,Page26.row202,Page26.row202_checked⟩,
  ⟨203,Page26.row203,Page26.row203_checked⟩,
  ⟨204,Page26.row204,Page26.row204_checked⟩,
  ⟨205,Page27.row205,Page27.row205_checked⟩,
  ⟨207,Page27.row207,Page27.row207_checked⟩,
  ⟨208,Page27.row208,Page27.row208_checked⟩,
  ⟨209,Page27.row209,Page27.row209_checked⟩,
  ⟨210,Page27.row210,Page27.row210_checked⟩,
  ⟨211,Page28.row211,Page28.row211_checked⟩,
  ⟨214,Page28.row214,Page28.row214_checked⟩,
  ⟨215,Page28.row215,Page28.row215_checked⟩,
  ⟨218,Page28.row218,Page28.row218_checked⟩,
  ⟨220,Page28.row220,Page28.row220_checked⟩,
  ⟨221,Page29.row221,Page29.row221_checked⟩,
  ⟨222,Page29.row222,Page29.row222_checked⟩,
  ⟨224,Page29.row224,Page29.row224_checked⟩,
  ⟨226,Page29.row226,Page29.row226_checked⟩,
  ⟨227,Page29.row227,Page29.row227_checked⟩,
  ⟨228,Page30.row228,Page30.row228_checked⟩,
  ⟨229,Page30.row229,Page30.row229_checked⟩,
  ⟨230,Page30.row230,Page30.row230_checked⟩,
  ⟨231,Page30.row231,Page30.row231_checked⟩,
  ⟨232,Page30.row232,Page30.row232_checked⟩,
  ⟨233,Page31.row233,Page31.row233_checked⟩,
  ⟨234,Page31.row234,Page31.row234_checked⟩,
  ⟨235,Page31.row235,Page31.row235_checked⟩,
  ⟨236,Page31.row236,Page31.row236_checked⟩,
  ⟨237,Page31.row237,Page31.row237_checked⟩,
  ⟨238,Page32.row238,Page32.row238_checked⟩,
  ⟨240,Page32.row240,Page32.row240_checked⟩,
  ⟨241,Page32.row241,Page32.row241_checked⟩,
  ⟨243,Page32.row243,Page32.row243_checked⟩,
  ⟨244,Page32.row244,Page32.row244_checked⟩,
  ⟨245,Page33.row245,Page33.row245_checked⟩,
  ⟨247,Page33.row247,Page33.row247_checked⟩,
  ⟨248,Page33.row248,Page33.row248_checked⟩,
  ⟨250,Page33.row250,Page33.row250_checked⟩,
  ⟨251,Page33.row251,Page33.row251_checked⟩,
  ⟨252,Page34.row252,Page34.row252_checked⟩,
  ⟨254,Page34.row254,Page34.row254_checked⟩,
  ⟨255,Page34.row255,Page34.row255_checked⟩,
  ⟨256,Page34.row256,Page34.row256_checked⟩,
  ⟨258,Page34.row258,Page34.row258_checked⟩,
  ⟨259,Page35.row259,Page35.row259_checked⟩,
  ⟨260,Page35.row260,Page35.row260_checked⟩,
  ⟨261,Page35.row261,Page35.row261_checked⟩,
  ⟨262,Page35.row262,Page35.row262_checked⟩,
  ⟨264,Page35.row264,Page35.row264_checked⟩,
  ⟨265,Page36.row265,Page36.row265_checked⟩,
  ⟨266,Page36.row266,Page36.row266_checked⟩,
  ⟨269,Page36.row269,Page36.row269_checked⟩,
  ⟨270,Page36.row270,Page36.row270_checked⟩,
  ⟨272,Page36.row272,Page36.row272_checked⟩,
  ⟨273,Page37.row273,Page37.row273_checked⟩,
  ⟨275,Page37.row275,Page37.row275_checked⟩,
  ⟨276,Page37.row276,Page37.row276_checked⟩,
  ⟨277,Page37.row277,Page37.row277_checked⟩,
  ⟨278,Page37.row278,Page37.row278_checked⟩,
  ⟨279,Page38.row279,Page38.row279_checked⟩,
  ⟨280,Page38.row280,Page38.row280_checked⟩,
  ⟨281,Page38.row281,Page38.row281_checked⟩,
  ⟨282,Page38.row282,Page38.row282_checked⟩,
  ⟨283,Page38.row283,Page38.row283_checked⟩,
  ⟨284,Page39.row284,Page39.row284_checked⟩,
  ⟨287,Page39.row287,Page39.row287_checked⟩,
  ⟨289,Page39.row289,Page39.row289_checked⟩,
  ⟨290,Page39.row290,Page39.row290_checked⟩,
  ⟨291,Page39.row291,Page39.row291_checked⟩,
  ⟨292,Page40.row292,Page40.row292_checked⟩,
  ⟨293,Page40.row293,Page40.row293_checked⟩,
  ⟨294,Page40.row294,Page40.row294_checked⟩,
  ⟨295,Page40.row295,Page40.row295_checked⟩,
  ⟨296,Page40.row296,Page40.row296_checked⟩,
  ⟨297,Page41.row297,Page41.row297_checked⟩,
  ⟨298,Page41.row298,Page41.row298_checked⟩,
  ⟨299,Page41.row299,Page41.row299_checked⟩,
  ⟨300,Page41.row300,Page41.row300_checked⟩,
  ⟨301,Page41.row301,Page41.row301_checked⟩,
  ⟨302,Page42.row302,Page42.row302_checked⟩,
  ⟨303,Page42.row303,Page42.row303_checked⟩,
  ⟨305,Page42.row305,Page42.row305_checked⟩,
  ⟨306,Page42.row306,Page42.row306_checked⟩,
  ⟨307,Page42.row307,Page42.row307_checked⟩,
  ⟨308,Page43.row308,Page43.row308_checked⟩,
  ⟨310,Page43.row310,Page43.row310_checked⟩,
  ⟨311,Page43.row311,Page43.row311_checked⟩,
  ⟨312,Page43.row312,Page43.row312_checked⟩,
  ⟨313,Page43.row313,Page43.row313_checked⟩,
  ⟨314,Page44.row314,Page44.row314_checked⟩,
  ⟨315,Page44.row315,Page44.row315_checked⟩,
  ⟨316,Page44.row316,Page44.row316_checked⟩,
  ⟨317,Page44.row317,Page44.row317_checked⟩,
  ⟨318,Page44.row318,Page44.row318_checked⟩,
  ⟨322,Page45.row322,Page45.row322_checked⟩,
  ⟨323,Page45.row323,Page45.row323_checked⟩,
  ⟨325,Page45.row325,Page45.row325_checked⟩,
  ⟨326,Page45.row326,Page45.row326_checked⟩,
  ⟨327,Page45.row327,Page45.row327_checked⟩,
  ⟨328,Page46.row328,Page46.row328_checked⟩,
  ⟨329,Page46.row329,Page46.row329_checked⟩,
  ⟨331,Page46.row331,Page46.row331_checked⟩,
  ⟨332,Page46.row332,Page46.row332_checked⟩,
  ⟨333,Page46.row333,Page46.row333_checked⟩,
  ⟨334,Page47.row334,Page47.row334_checked⟩,
  ⟨335,Page47.row335,Page47.row335_checked⟩,
  ⟨336,Page47.row336,Page47.row336_checked⟩,
  ⟨337,Page47.row337,Page47.row337_checked⟩,
  ⟨338,Page47.row338,Page47.row338_checked⟩,
  ⟨340,Page48.row340,Page48.row340_checked⟩,
  ⟨341,Page48.row341,Page48.row341_checked⟩,
  ⟨342,Page48.row342,Page48.row342_checked⟩,
  ⟨343,Page48.row343,Page48.row343_checked⟩,
  ⟨346,Page48.row346,Page48.row346_checked⟩,
  ⟨347,Page49.row347,Page49.row347_checked⟩,
  ⟨348,Page49.row348,Page49.row348_checked⟩,
  ⟨350,Page49.row350,Page49.row350_checked⟩,
  ⟨352,Page49.row352,Page49.row352_checked⟩,
  ⟨353,Page49.row353,Page49.row353_checked⟩,
  ⟨354,Page50.row354,Page50.row354_checked⟩,
  ⟨355,Page50.row355,Page50.row355_checked⟩,
  ⟨357,Page50.row357,Page50.row357_checked⟩,
  ⟨360,Page50.row360,Page50.row360_checked⟩,
  ⟨361,Page50.row361,Page50.row361_checked⟩,
  ⟨362,Page51.row362,Page51.row362_checked⟩,
  ⟨363,Page51.row363,Page51.row363_checked⟩,
  ⟨365,Page51.row365,Page51.row365_checked⟩,
  ⟨367,Page51.row367,Page51.row367_checked⟩,
  ⟨370,Page51.row370,Page51.row370_checked⟩,
  ⟨371,Page52.row371,Page52.row371_checked⟩,
  ⟨372,Page52.row372,Page52.row372_checked⟩,
  ⟨373,Page52.row373,Page52.row373_checked⟩,
  ⟨375,Page52.row375,Page52.row375_checked⟩,
  ⟨376,Page52.row376,Page52.row376_checked⟩,
  ⟨377,Page53.row377,Page53.row377_checked⟩,
  ⟨379,Page53.row379,Page53.row379_checked⟩,
  ⟨380,Page53.row380,Page53.row380_checked⟩,
  ⟨381,Page53.row381,Page53.row381_checked⟩,
  ⟨385,Page53.row385,Page53.row385_checked⟩,
  ⟨386,Page54.row386,Page54.row386_checked⟩,
  ⟨387,Page54.row387,Page54.row387_checked⟩,
  ⟨388,Page54.row388,Page54.row388_checked⟩,
  ⟨389,Page54.row389,Page54.row389_checked⟩,
  ⟨390,Page54.row390,Page54.row390_checked⟩,
  ⟨391,Page55.row391,Page55.row391_checked⟩,
  ⟨392,Page55.row392,Page55.row392_checked⟩,
  ⟨393,Page55.row393,Page55.row393_checked⟩,
  ⟨394,Page55.row394,Page55.row394_checked⟩,
  ⟨395,Page55.row395,Page55.row395_checked⟩,
  ⟨396,Page56.row396,Page56.row396_checked⟩,
  ⟨397,Page56.row397,Page56.row397_checked⟩,
  ⟨398,Page56.row398,Page56.row398_checked⟩,
  ⟨399,Page56.row399,Page56.row399_checked⟩,
  ⟨400,Page56.row400,Page56.row400_checked⟩,
  ⟨401,Page57.row401,Page57.row401_checked⟩,
  ⟨402,Page57.row402,Page57.row402_checked⟩,
  ⟨403,Page57.row403,Page57.row403_checked⟩,
  ⟨404,Page57.row404,Page57.row404_checked⟩,
  ⟨405,Page57.row405,Page57.row405_checked⟩,
  ⟨406,Page58.row406,Page58.row406_checked⟩,
  ⟨407,Page58.row407,Page58.row407_checked⟩,
  ⟨409,Page58.row409,Page58.row409_checked⟩,
  ⟨410,Page58.row410,Page58.row410_checked⟩,
  ⟨411,Page58.row411,Page58.row411_checked⟩,
  ⟨412,Page59.row412,Page59.row412_checked⟩,
  ⟨413,Page59.row413,Page59.row413_checked⟩,
  ⟨414,Page59.row414,Page59.row414_checked⟩,
  ⟨415,Page59.row415,Page59.row415_checked⟩,
  ⟨416,Page59.row416,Page59.row416_checked⟩,
  ⟨417,Page60.row417,Page60.row417_checked⟩,
  ⟨419,Page60.row419,Page60.row419_checked⟩,
  ⟨421,Page60.row421,Page60.row421_checked⟩,
  ⟨422,Page60.row422,Page60.row422_checked⟩,
  ⟨423,Page60.row423,Page60.row423_checked⟩,
  ⟨424,Page61.row424,Page61.row424_checked⟩,
  ⟨425,Page61.row425,Page61.row425_checked⟩,
  ⟨426,Page61.row426,Page61.row426_checked⟩,
  ⟨427,Page61.row427,Page61.row427_checked⟩,
  ⟨428,Page61.row428,Page61.row428_checked⟩,
  ⟨429,Page62.row429,Page62.row429_checked⟩,
  ⟨430,Page62.row430,Page62.row430_checked⟩,
  ⟨432,Page62.row432,Page62.row432_checked⟩,
  ⟨433,Page62.row433,Page62.row433_checked⟩,
  ⟨434,Page62.row434,Page62.row434_checked⟩,
  ⟨435,Page63.row435,Page63.row435_checked⟩,
  ⟨436,Page63.row436,Page63.row436_checked⟩,
  ⟨437,Page63.row437,Page63.row437_checked⟩,
  ⟨439,Page63.row439,Page63.row439_checked⟩,
  ⟨440,Page63.row440,Page63.row440_checked⟩,
  ⟨442,Page64.row442,Page64.row442_checked⟩,
  ⟨443,Page64.row443,Page64.row443_checked⟩,
  ⟨444,Page64.row444,Page64.row444_checked⟩,
  ⟨445,Page64.row445,Page64.row445_checked⟩,
  ⟨446,Page64.row446,Page64.row446_checked⟩,
  ⟨449,Page65.row449,Page65.row449_checked⟩,
  ⟨451,Page65.row451,Page65.row451_checked⟩,
  ⟨452,Page65.row452,Page65.row452_checked⟩,
  ⟨454,Page65.row454,Page65.row454_checked⟩,
  ⟨455,Page65.row455,Page65.row455_checked⟩,
  ⟨457,Page66.row457,Page66.row457_checked⟩,
  ⟨458,Page66.row458,Page66.row458_checked⟩,
  ⟨459,Page66.row459,Page66.row459_checked⟩,
  ⟨461,Page66.row461,Page66.row461_checked⟩,
  ⟨462,Page66.row462,Page66.row462_checked⟩,
  ⟨464,Page67.row464,Page67.row464_checked⟩,
  ⟨466,Page67.row466,Page67.row466_checked⟩,
  ⟨467,Page67.row467,Page67.row467_checked⟩,
  ⟨468,Page67.row468,Page67.row468_checked⟩,
  ⟨473,Page67.row473,Page67.row473_checked⟩,
  ⟨475,Page68.row475,Page68.row475_checked⟩,
  ⟨476,Page68.row476,Page68.row476_checked⟩,
  ⟨477,Page68.row477,Page68.row477_checked⟩,
  ⟨478,Page68.row478,Page68.row478_checked⟩,
  ⟨479,Page68.row479,Page68.row479_checked⟩,
  ⟨480,Page69.row480,Page69.row480_checked⟩,
  ⟨481,Page69.row481,Page69.row481_checked⟩,
  ⟨482,Page69.row482,Page69.row482_checked⟩,
  ⟨484,Page69.row484,Page69.row484_checked⟩,
  ⟨486,Page69.row486,Page69.row486_checked⟩,
  ⟨487,Page70.row487,Page70.row487_checked⟩,
  ⟨488,Page70.row488,Page70.row488_checked⟩,
  ⟨489,Page70.row489,Page70.row489_checked⟩,
  ⟨490,Page70.row490,Page70.row490_checked⟩,
  ⟨491,Page70.row491,Page70.row491_checked⟩,
  ⟨493,Page71.row493,Page71.row493_checked⟩,
  ⟨494,Page71.row494,Page71.row494_checked⟩,
  ⟨495,Page71.row495,Page71.row495_checked⟩,
  ⟨496,Page71.row496,Page71.row496_checked⟩,
  ⟨498,Page71.row498,Page71.row498_checked⟩,
  ⟨500,Page72.row500,Page72.row500_checked⟩,
  ⟨502,Page72.row502,Page72.row502_checked⟩,
  ⟨504,Page72.row504,Page72.row504_checked⟩,
  ⟨505,Page72.row505,Page72.row505_checked⟩,
  ⟨506,Page72.row506,Page72.row506_checked⟩,
  ⟨507,Page73.row507,Page73.row507_checked⟩,
  ⟨509,Page73.row509,Page73.row509_checked⟩,
  ⟨510,Page73.row510,Page73.row510_checked⟩,
  ⟨512,Page73.row512,Page73.row512_checked⟩,
  ⟨513,Page73.row513,Page73.row513_checked⟩,
  ⟨514,Page74.row514,Page74.row514_checked⟩,
  ⟨515,Page74.row515,Page74.row515_checked⟩,
  ⟨516,Page74.row516,Page74.row516_checked⟩,
  ⟨517,Page74.row517,Page74.row517_checked⟩,
  ⟨518,Page74.row518,Page74.row518_checked⟩,
  ⟨519,Page75.row519,Page75.row519_checked⟩,
  ⟨521,Page75.row521,Page75.row521_checked⟩,
  ⟨523,Page75.row523,Page75.row523_checked⟩,
  ⟨524,Page75.row524,Page75.row524_checked⟩,
  ⟨525,Page75.row525,Page75.row525_checked⟩,
  ⟨526,Page76.row526,Page76.row526_checked⟩,
  ⟨528,Page76.row528,Page76.row528_checked⟩,
  ⟨531,Page76.row531,Page76.row531_checked⟩,
  ⟨532,Page76.row532,Page76.row532_checked⟩,
  ⟨533,Page76.row533,Page76.row533_checked⟩,
  ⟨534,Page77.row534,Page77.row534_checked⟩,
  ⟨535,Page77.row535,Page77.row535_checked⟩,
  ⟨536,Page77.row536,Page77.row536_checked⟩,
  ⟨537,Page77.row537,Page77.row537_checked⟩,
  ⟨538,Page77.row538,Page77.row538_checked⟩,
  ⟨539,Page78.row539,Page78.row539_checked⟩,
  ⟨540,Page78.row540,Page78.row540_checked⟩,
  ⟨541,Page78.row541,Page78.row541_checked⟩,
  ⟨542,Page78.row542,Page78.row542_checked⟩,
  ⟨543,Page78.row543,Page78.row543_checked⟩,
  ⟨544,Page79.row544,Page79.row544_checked⟩,
  ⟨545,Page79.row545,Page79.row545_checked⟩,
  ⟨547,Page79.row547,Page79.row547_checked⟩,
  ⟨548,Page79.row548,Page79.row548_checked⟩,
  ⟨550,Page79.row550,Page79.row550_checked⟩,
  ⟨552,Page80.row552,Page80.row552_checked⟩,
  ⟨553,Page80.row553,Page80.row553_checked⟩,
  ⟨554,Page80.row554,Page80.row554_checked⟩,
  ⟨555,Page80.row555,Page80.row555_checked⟩,
  ⟨556,Page80.row556,Page80.row556_checked⟩,
  ⟨558,Page81.row558,Page81.row558_checked⟩,
  ⟨559,Page81.row559,Page81.row559_checked⟩,
  ⟨560,Page81.row560,Page81.row560_checked⟩,
  ⟨561,Page81.row561,Page81.row561_checked⟩,
  ⟨563,Page81.row563,Page81.row563_checked⟩,
  ⟨564,Page82.row564,Page82.row564_checked⟩,
  ⟨565,Page82.row565,Page82.row565_checked⟩,
  ⟨566,Page82.row566,Page82.row566_checked⟩,
  ⟨567,Page82.row567,Page82.row567_checked⟩,
  ⟨568,Page82.row568,Page82.row568_checked⟩,
  ⟨569,Page83.row569,Page83.row569_checked⟩,
  ⟨571,Page83.row571,Page83.row571_checked⟩,
  ⟨573,Page83.row573,Page83.row573_checked⟩,
  ⟨574,Page83.row574,Page83.row574_checked⟩,
  ⟨575,Page83.row575,Page83.row575_checked⟩,
  ⟨576,Page84.row576,Page84.row576_checked⟩,
  ⟨577,Page84.row577,Page84.row577_checked⟩,
  ⟨579,Page84.row579,Page84.row579_checked⟩,
  ⟨580,Page84.row580,Page84.row580_checked⟩,
  ⟨581,Page84.row581,Page84.row581_checked⟩,
  ⟨582,Page85.row582,Page85.row582_checked⟩,
  ⟨583,Page85.row583,Page85.row583_checked⟩,
  ⟨584,Page85.row584,Page85.row584_checked⟩,
  ⟨585,Page85.row585,Page85.row585_checked⟩,
  ⟨586,Page85.row586,Page85.row586_checked⟩,
  ⟨587,Page86.row587,Page86.row587_checked⟩,
  ⟨589,Page86.row589,Page86.row589_checked⟩,
  ⟨590,Page86.row590,Page86.row590_checked⟩,
  ⟨591,Page86.row591,Page86.row591_checked⟩,
  ⟨592,Page86.row592,Page86.row592_checked⟩,
  ⟨593,Page87.row593,Page87.row593_checked⟩,
  ⟨594,Page87.row594,Page87.row594_checked⟩,
  ⟨596,Page87.row596,Page87.row596_checked⟩,
  ⟨597,Page87.row597,Page87.row597_checked⟩,
  ⟨598,Page87.row598,Page87.row598_checked⟩,
  ⟨599,Page88.row599,Page88.row599_checked⟩,
  ⟨600,Page88.row600,Page88.row600_checked⟩,
  ⟨601,Page88.row601,Page88.row601_checked⟩,
  ⟨602,Page88.row602,Page88.row602_checked⟩,
  ⟨603,Page88.row603,Page88.row603_checked⟩,
  ⟨604,Page89.row604,Page89.row604_checked⟩,
  ⟨605,Page89.row605,Page89.row605_checked⟩,
  ⟨606,Page89.row606,Page89.row606_checked⟩,
  ⟨607,Page89.row607,Page89.row607_checked⟩,
  ⟨608,Page89.row608,Page89.row608_checked⟩,
  ⟨609,Page90.row609,Page90.row609_checked⟩,
  ⟨611,Page90.row611,Page90.row611_checked⟩,
  ⟨612,Page90.row612,Page90.row612_checked⟩,
  ⟨615,Page90.row615,Page90.row615_checked⟩,
  ⟨616,Page90.row616,Page90.row616_checked⟩,
  ⟨617,Page91.row617,Page91.row617_checked⟩,
  ⟨618,Page91.row618,Page91.row618_checked⟩,
  ⟨619,Page91.row619,Page91.row619_checked⟩,
  ⟨620,Page91.row620,Page91.row620_checked⟩,
  ⟨621,Page91.row621,Page91.row621_checked⟩,
  ⟨622,Page92.row622,Page92.row622_checked⟩,
  ⟨623,Page92.row623,Page92.row623_checked⟩,
  ⟨624,Page92.row624,Page92.row624_checked⟩,
  ⟨625,Page92.row625,Page92.row625_checked⟩,
  ⟨626,Page92.row626,Page92.row626_checked⟩,
  ⟨627,Page93.row627,Page93.row627_checked⟩,
  ⟨628,Page93.row628,Page93.row628_checked⟩,
  ⟨629,Page93.row629,Page93.row629_checked⟩,
  ⟨631,Page93.row631,Page93.row631_checked⟩,
  ⟨632,Page93.row632,Page93.row632_checked⟩
]

def ids : List Nat := rows.toList.map Checked.id

theorem size : rows.size=470 := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
theorem distinct_ids : ids.Nodup := by decide +kernel

def atIndex (i : Fin 470) : Checked := rows[i.val]'(size.symm ▸ i.isLt)

theorem by_id {n : Nat} (known : n∈ids) :
    ∃ e ∈ rows.toList, e.id=n ∧ (e.datum.frame && e.datum.enumeration && e.datum.histograms)=true := by
  obtain ⟨e,member,id⟩ := List.mem_map.mp known
  exact ⟨e,member,id,e.accepted⟩

#print axioms size
#print axioms distinct_ids
#print axioms by_id

end Erdos132.IntegralAnchor.Catalogue
