import XorDataCore

namespace EricksonXorArithmetic

def bp0 : PosBlock := ⟨0,#[0,2,0,3,0,0,4,69,0,0,5,0,70,1031,8200,6,0,0,71,0,1032,7,136,0],by decide +kernel⟩

def bp1 : PosBlock := ⟨24,#[65546,72,0,0,8,0,137,8202,0,73,1098,0,9,1034,8267,138,0,8203,74,0,1099,10,0,1035],by decide +kernel⟩

def bp2 : PosBlock := ⟨48,#[0,139,2060,0,75,0,65613,11,9229,204,1036,0,140,8269,2061,76,8205,0,12,1101,0,205,1037,0],by decide +kernel⟩

def bp3 : PosBlock := ⟨72,#[141,0,8270,77,66575,8206,13,0,1102,65615,206,1038,65551,142,0,0,78,2063,0,14,16400,65680,1103,0],by decide +kernel⟩

def bp4 : PosBlock := ⟨96,#[207,1039,9232,143,8336,2128,79,8272,2064,15,8208,66577,272,1104,0,208,1040,0,144,65553,8337,80,73746,8273],by decide +kernel⟩

def bp5 : PosBlock := ⟨120,#[16,66642,8209,0,273,1105,65682,209,1041,65618,145,9234,65554,81,2130,0,17,2066,0,8210,16467,274,1106,16403],by decide +kernel⟩

def bp6 : PosBlock := ⟨144,#[210,1042,9299,146,8403,9235,82,8339,2131,18,8275,2067,0,8211,66644,275,1107,66580,211,1043,0,147,65620,8404],by decide +kernel⟩

def bp7 : PosBlock := ⟨168,#[83,65556,8340,19,73813,8276,2068,340,8212,0,276,1108,10261,212,1044,65685,148,9301,65621,84,9237,65557,20,2133],by decide +kernel⟩

theorem xneg0 : ineligible 0 = true := by decide +kernel

theorem xneg1 : ineligible 1 = true := by decide +kernel

theorem xneg2 : ineligible 2 = true := by decide +kernel

theorem xneg3 : ineligible 3 = true := by decide +kernel

theorem xneg4 : ineligible 4 = true := by decide +kernel

end EricksonXorArithmetic
