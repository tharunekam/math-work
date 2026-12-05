import ResidualTypes

namespace EricksonInterior.Residual
open OMA.EricksonBoundary

inductive Entry where
  | marked : MarkedCase → Entry
  | hom : HomogeneousCase → Entry
  deriving Inhabited

def colors : Entry → Nat | .marked w => w.c | .hom w => w.c
def avoided : Entry → Nat | .marked w => w.m | .hom w => w.m

def good : Entry → Bool
  | .marked w => markedEntry w
  | .hom w => decide (w.a+w.b≤2*w.c) && homogeneousEntry w

def b0 : Array Entry := #[
  .marked ⟨12,8,3,3,1,1,true,true⟩,
  .hom ⟨13,9,2,3,0,0,2,2,2⟩,
  .marked ⟨14,10,2,4,2,3,false,false⟩,
  .marked ⟨15,11,2,5,0,4,false,false⟩,
  .hom ⟨15,9,1,4,0,0,2,2,2⟩,
  .marked ⟨16,10,3,3,3,3,false,false⟩,
  .marked ⟨17,11,3,4,0,4,false,false⟩,
  .marked ⟨18,12,3,4,1,4,false,false⟩,
  .marked ⟨19,13,3,4,2,4,false,false⟩,
  .marked ⟨20,14,3,5,0,4,false,false⟩,
  .marked ⟨21,15,3,5,0,5,false,false⟩,
  .marked ⟨22,16,3,5,1,5,true,false⟩,
  .marked ⟨23,17,4,5,0,2,false,false⟩,
  .marked ⟨24,18,4,5,0,3,false,false⟩,
  .marked ⟨25,19,4,5,0,4,false,false⟩,
  .marked ⟨28,22,3,7,0,6,false,false⟩]

def b1 : Array Entry := #[
  .hom ⟨19,11,2,4,1,2,2,1,2⟩,
  .hom ⟨20,12,2,4,0,1,2,2,2⟩,
  .marked ⟨21,13,2,6,2,6,false,false⟩,
  .marked ⟨24,16,3,7,1,1,true,false⟩,
  .marked ⟨25,17,4,4,4,4,false,false⟩,
  .marked ⟨24,14,3,7,1,1,true,true⟩,
  .marked ⟨25,15,3,6,0,6,false,false⟩,
  .marked ⟨26,16,3,6,1,6,true,false⟩,
  .marked ⟨27,17,2,8,2,8,false,false⟩,
  .marked ⟨32,22,2,10,2,9,false,false⟩,
  .marked ⟨33,23,2,11,0,10,false,false⟩,
  .marked ⟨27,15,4,5,1,5,false,false⟩,
  .marked ⟨28,16,5,5,1,1,false,false⟩,
  .hom ⟨29,17,0,7,0,0,2,2,0⟩,
  .hom ⟨30,18,0,8,0,0,2,1,0⟩,
  .hom ⟨31,19,1,7,0,1,2,1,2⟩]

def b2 : Array Entry := #[
  .hom ⟨32,20,2,6,1,2,2,1,2⟩,
  .marked ⟨33,21,4,6,3,5,false,false⟩,
  .marked ⟨34,22,4,7,0,5,false,false⟩,
  .marked ⟨35,23,4,7,0,6,false,false⟩,
  .marked ⟨38,26,5,7,1,1,true,true⟩,
  .hom ⟨39,27,1,8,0,1,2,1,2⟩,
  .hom ⟨40,28,2,7,1,2,2,1,2⟩,
  .hom ⟨41,29,3,6,1,0,2,2,2⟩,
  .hom ⟨42,30,3,6,1,1,2,2,2⟩,
  .hom ⟨43,31,2,7,0,0,2,2,2⟩,
  .hom ⟨44,32,2,7,0,1,2,2,2⟩,
  .marked ⟨45,33,4,8,4,8,false,false⟩,
  .marked ⟨46,34,4,9,0,9,false,false⟩,
  .marked ⟨47,35,4,9,1,9,false,false⟩,
  .marked ⟨48,36,4,9,2,9,false,false⟩,
  .marked ⟨49,37,4,10,0,8,false,false⟩]

def b3 : Array Entry := #[
  .marked ⟨52,40,4,10,1,10,false,false⟩,
  .marked ⟨53,41,4,10,2,10,false,false⟩,
  .marked ⟨54,42,4,11,0,9,false,false⟩,
  .marked ⟨55,43,4,11,0,10,false,false⟩,
  .marked ⟨60,48,6,8,3,8,false,false⟩,
  .marked ⟨61,49,6,8,4,8,false,false⟩,
  .marked ⟨62,50,6,8,5,8,false,false⟩,
  .marked ⟨63,51,4,12,4,10,false,false⟩,
  .marked ⟨64,52,4,13,0,11,false,false⟩,
  .marked ⟨65,53,4,13,0,12,false,false⟩,
  .hom ⟨32,18,3,5,0,1,2,2,2⟩,
  .marked ⟨33,19,2,10,2,10,false,false⟩,
  .marked ⟨38,24,3,9,1,9,false,false⟩,
  .marked ⟨39,25,2,12,2,12,false,false⟩,
  .marked ⟨44,30,4,8,3,8,false,false⟩,
  .marked ⟨45,31,2,14,2,14,false,false⟩]

def b4 : Array Entry := #[
  .marked ⟨38,22,5,7,1,1,true,true⟩,
  .marked ⟨39,23,2,12,2,12,false,false⟩,
  .marked ⟨44,28,5,7,1,7,false,false⟩,
  .marked ⟨45,29,2,14,2,14,false,false⟩,
  .hom ⟨39,21,1,8,0,1,2,1,2⟩,
  .marked ⟨40,22,3,9,3,9,false,false⟩,
  .marked ⟨41,23,3,10,0,10,false,false⟩,
  .marked ⟨42,24,3,10,1,10,false,false⟩,
  .marked ⟨43,25,3,10,2,10,false,false⟩,
  .marked ⟨44,26,3,11,0,10,false,false⟩,
  .marked ⟨45,27,3,11,0,11,false,false⟩,
  .marked ⟨46,28,3,11,1,11,true,false⟩,
  .marked ⟨47,29,4,11,1,1,true,true⟩,
  .hom ⟨48,30,1,9,0,1,2,2,1⟩,
  .marked ⟨49,31,6,6,6,6,false,false⟩,
  .marked ⟨50,32,6,7,0,7,false,false⟩]

def b5 : Array Entry := #[
  .marked ⟨51,33,6,7,1,7,false,false⟩,
  .marked ⟨52,34,3,12,3,12,false,false⟩,
  .marked ⟨53,35,3,13,0,13,false,false⟩,
  .marked ⟨54,36,3,13,1,13,false,false⟩,
  .marked ⟨55,37,3,13,2,13,false,false⟩,
  .marked ⟨60,42,4,12,0,11,false,false⟩,
  .marked ⟨61,43,4,12,0,12,false,false⟩,
  .marked ⟨62,44,4,12,1,12,false,false⟩,
  .marked ⟨63,45,4,12,2,12,false,false⟩,
  .marked ⟨64,46,3,15,3,15,false,false⟩,
  .marked ⟨65,47,3,16,0,16,false,false⟩,
  .marked ⟨70,52,3,17,1,17,true,false⟩,
  .marked ⟨71,53,4,17,1,1,true,false⟩,
  .marked ⟨72,54,6,10,1,10,false,false⟩,
  .marked ⟨73,55,6,10,2,10,false,false⟩,
  .marked ⟨74,56,6,10,3,10,false,false⟩]

def b6 : Array Entry := #[
  .marked ⟨75,57,3,18,3,17,false,false⟩,
  .marked ⟨76,58,3,19,0,18,false,false⟩,
  .marked ⟨43,23,5,7,0,7,false,false⟩,
  .marked ⟨44,24,5,7,1,7,false,false⟩,
  .marked ⟨45,25,2,14,2,14,false,false⟩,
  .marked ⟨51,27,4,10,0,10,false,false⟩,
  .marked ⟨52,28,4,10,1,10,true,false⟩,
  .marked ⟨53,29,5,10,1,1,true,true⟩,
  .hom ⟨54,30,2,8,0,1,2,2,2⟩,
  .marked ⟨55,31,4,10,4,10,false,false⟩,
  .marked ⟨60,36,6,8,4,7,false,false⟩,
  .marked ⟨61,37,6,8,4,8,false,false⟩,
  .marked ⟨62,38,6,9,0,7,false,false⟩,
  .marked ⟨63,39,6,9,0,8,false,false⟩,
  .marked ⟨64,40,6,9,0,9,false,false⟩,
  .marked ⟨65,41,4,12,4,12,false,false⟩]

def b7 : Array Entry := #[
  .marked ⟨70,46,4,13,4,13,false,false⟩,
  .marked ⟨71,47,4,14,0,14,false,false⟩,
  .marked ⟨72,48,4,14,1,14,false,false⟩,
  .marked ⟨73,49,4,14,2,14,false,false⟩,
  .marked ⟨74,50,4,14,3,14,false,false⟩,
  .marked ⟨75,51,4,14,4,14,false,false⟩,
  .marked ⟨76,52,4,15,0,15,false,false⟩,
  .marked ⟨77,53,4,15,1,15,true,false⟩,
  .marked ⟨82,58,8,9,0,9,false,false⟩,
  .marked ⟨83,59,8,9,1,9,false,false⟩,
  .marked ⟨84,60,8,9,2,9,false,false⟩,
  .marked ⟨85,61,4,16,4,16,false,false⟩,
  .marked ⟨102,78,6,14,3,14,false,false⟩,
  .marked ⟨103,79,6,15,0,12,false,false⟩,
  .marked ⟨104,80,6,15,0,13,false,false⟩,
  .marked ⟨105,81,4,20,4,20,false,false⟩]

def b8 : Array Entry := #[
  .marked ⟨106,82,4,21,0,21,false,false⟩,
  .marked ⟨107,83,4,21,1,21,false,false⟩,
  .marked ⟨108,84,4,21,2,21,false,false⟩,
  .marked ⟨109,85,4,21,3,21,false,false⟩,
  .marked ⟨110,86,4,21,4,21,false,false⟩,
  .marked ⟨111,87,4,22,0,22,false,false⟩,
  .marked ⟨112,88,4,22,1,22,false,false⟩,
  .marked ⟨113,89,4,22,2,22,false,false⟩,
  .marked ⟨114,90,4,22,3,22,false,false⟩,
  .marked ⟨115,91,4,22,4,22,false,false⟩,
  .marked ⟨63,33,6,8,6,8,false,false⟩,
  .marked ⟨64,34,3,15,3,15,false,false⟩,
  .marked ⟨65,35,3,16,0,16,false,false⟩,
  .marked ⟨66,36,3,16,1,16,false,false⟩,
  .marked ⟨67,37,3,16,2,16,false,false⟩,
  .marked ⟨68,38,3,17,0,16,false,false⟩]

def b9 : Array Entry := #[
  .marked ⟨69,39,3,17,0,17,false,false⟩,
  .marked ⟨70,40,3,17,1,17,true,false⟩,
  .marked ⟨71,41,4,17,1,1,true,true⟩,
  .hom ⟨72,42,5,8,1,1,2,1,2⟩,
  .hom ⟨73,43,5,11,2,2,2,1,1⟩,
  .hom ⟨74,44,6,11,2,1,2,1,1⟩,
  .hom ⟨75,45,3,17,2,2,0,2,2⟩,
  .marked ⟨76,46,3,18,3,18,false,false⟩,
  .marked ⟨77,47,3,19,0,19,false,false⟩,
  .marked ⟨82,52,3,20,1,20,true,false⟩,
  .marked ⟨83,53,4,20,1,1,true,true⟩,
  .marked ⟨84,54,8,9,2,9,false,false⟩,
  .marked ⟨85,55,9,9,1,2,false,false⟩,
  .marked ⟨86,56,7,10,5,10,false,false⟩,
  .marked ⟨87,57,7,10,6,10,false,false⟩,
  .marked ⟨88,58,3,21,3,21,false,false⟩]

def b10 : Array Entry := #[
  .marked ⟨89,59,3,22,0,22,false,false⟩,
  .marked ⟨90,60,3,22,1,22,false,false⟩,
  .marked ⟨91,61,3,22,2,22,false,false⟩,
  .marked ⟨96,66,6,13,4,13,false,false⟩,
  .marked ⟨97,67,6,13,5,13,false,false⟩,
  .marked ⟨98,68,6,14,0,13,false,false⟩,
  .marked ⟨99,69,6,14,0,14,false,false⟩,
  .marked ⟨100,70,3,24,3,24,false,false⟩,
  .marked ⟨101,71,3,25,0,25,false,false⟩,
  .marked ⟨102,72,3,25,1,25,false,false⟩,
  .marked ⟨103,73,3,25,2,25,false,false⟩,
  .marked ⟨104,74,3,26,0,25,false,false⟩,
  .marked ⟨105,75,3,26,0,26,false,false⟩,
  .marked ⟨106,76,3,26,1,26,true,false⟩,
  .marked ⟨107,77,4,26,1,1,true,true⟩,
  .marked ⟨108,78,6,15,6,11,false,false⟩]

def b11 : Array Entry := #[
  .marked ⟨109,79,6,16,0,12,false,false⟩,
  .marked ⟨110,80,6,16,0,13,false,false⟩,
  .marked ⟨111,81,6,16,0,14,false,false⟩,
  .marked ⟨112,82,3,27,3,27,false,false⟩,
  .marked ⟨113,83,3,28,0,28,false,false⟩,
  .marked ⟨114,84,3,28,1,28,false,false⟩,
  .marked ⟨115,85,3,28,2,28,false,false⟩,
  .marked ⟨116,86,3,29,0,28,false,false⟩,
  .marked ⟨117,87,3,29,0,29,false,false⟩,
  .marked ⟨118,88,3,29,1,29,true,false⟩,
  .marked ⟨119,89,4,29,1,1,true,false⟩,
  .hom ⟨75,39,3,9,1,1,2,2,2⟩,
  .hom ⟨76,40,2,10,0,0,2,2,2⟩,
  .marked ⟨77,41,6,10,6,10,false,false⟩,
  .marked ⟨82,46,7,10,1,10,true,false⟩,
  .marked ⟨83,47,8,10,1,1,true,true⟩]

def b12 : Array Entry := #[
  .hom ⟨84,48,2,13,1,2,2,1,1⟩,
  .marked ⟨85,49,4,16,4,16,false,false⟩,
  .hom ⟨92,56,5,9,1,0,2,2,2⟩,
  .marked ⟨93,57,4,18,3,17,false,false⟩,
  .marked ⟨94,58,4,19,0,17,false,false⟩,
  .marked ⟨95,59,4,19,0,18,false,false⟩,
  .marked ⟨102,66,6,14,3,14,false,false⟩,
  .marked ⟨103,67,6,14,4,14,false,false⟩,
  .marked ⟨104,68,6,15,0,13,false,false⟩,
  .marked ⟨105,69,4,20,4,20,false,false⟩,
  .marked ⟨106,70,4,21,0,21,false,false⟩,
  .marked ⟨107,71,4,21,1,21,false,false⟩,
  .marked ⟨108,72,4,21,2,21,false,false⟩,
  .marked ⟨109,73,4,21,3,21,false,false⟩,
  .marked ⟨110,74,4,22,0,21,false,false⟩,
  .marked ⟨111,75,4,22,0,22,false,false⟩]

def b13 : Array Entry := #[
  .marked ⟨112,76,4,22,1,22,false,false⟩,
  .marked ⟨113,77,4,22,2,22,false,false⟩,
  .marked ⟨114,78,4,23,0,21,false,false⟩,
  .marked ⟨115,79,4,23,0,22,false,false⟩,
  .marked ⟨140,104,6,20,0,19,false,false⟩,
  .marked ⟨141,105,6,20,0,20,false,false⟩,
  .marked ⟨142,106,6,20,1,20,false,false⟩,
  .marked ⟨143,107,6,20,2,20,false,false⟩,
  .marked ⟨166,130,4,33,0,33,false,false⟩,
  .marked ⟨167,131,4,33,1,33,false,false⟩,
  .marked ⟨168,132,4,34,0,31,false,false⟩,
  .marked ⟨169,133,4,34,0,32,false,false⟩,
  .marked ⟨170,134,4,34,0,33,false,false⟩,
  .marked ⟨171,135,4,34,0,34,false,false⟩,
  .marked ⟨172,136,4,34,1,34,false,false⟩,
  .marked ⟨173,137,4,35,0,32,false,false⟩]

def b14 : Array Entry := #[
  .marked ⟨174,138,4,35,0,33,false,false⟩,
  .marked ⟨175,139,4,35,0,34,false,false⟩,
  .marked ⟨92,50,3,23,0,22,false,false⟩,
  .marked ⟨93,51,3,23,0,23,false,false⟩,
  .marked ⟨94,52,3,23,1,23,true,false⟩,
  .marked ⟨95,53,4,23,1,1,true,true⟩,
  .marked ⟨102,60,3,25,1,25,false,false⟩,
  .marked ⟨103,61,3,25,2,25,false,false⟩,
  .marked ⟨104,62,3,26,0,25,false,false⟩,
  .marked ⟨105,63,3,26,0,26,false,false⟩,
  .marked ⟨106,64,3,26,1,26,true,false⟩,
  .marked ⟨107,65,4,26,1,1,true,true⟩,
  .marked ⟨108,66,9,11,0,8,false,false⟩,
  .marked ⟨109,67,9,11,0,9,false,false⟩,
  .marked ⟨110,68,9,11,0,10,false,false⟩,
  .marked ⟨111,69,9,11,0,11,false,false⟩]

def b15 : Array Entry := #[
  .marked ⟨112,70,3,27,3,27,false,false⟩,
  .marked ⟨113,71,3,28,0,28,false,false⟩,
  .marked ⟨114,72,3,28,1,28,false,false⟩,
  .marked ⟨115,73,3,28,2,28,false,false⟩,
  .marked ⟨134,92,7,16,5,16,false,false⟩,
  .marked ⟨135,93,4,26,4,26,false,false⟩,
  .marked ⟨136,94,3,33,3,33,false,false⟩,
  .marked ⟨137,95,3,34,0,34,false,false⟩,
  .marked ⟨138,96,3,34,1,34,false,false⟩,
  .marked ⟨139,97,3,34,2,34,false,false⟩,
  .marked ⟨140,98,3,35,0,34,false,false⟩,
  .marked ⟨141,99,3,35,0,35,false,false⟩,
  .marked ⟨142,100,3,35,1,35,true,false⟩,
  .marked ⟨143,101,4,35,1,1,true,true⟩,
  .marked ⟨166,124,3,41,1,41,true,false⟩,
  .marked ⟨167,125,4,41,1,1,true,false⟩]

def b16 : Array Entry := #[
  .marked ⟨168,126,5,33,1,1,true,true⟩,
  .marked ⟨169,127,10,15,3,15,false,false⟩,
  .marked ⟨102,54,8,11,2,11,false,false⟩,
  .marked ⟨103,55,9,11,1,2,true,false⟩,
  .hom ⟨104,56,4,14,2,2,2,1,1⟩,
  .marked ⟨105,57,6,14,6,14,false,false⟩,
  .marked ⟨106,58,6,15,0,15,false,false⟩,
  .marked ⟨107,59,6,15,1,15,false,false⟩,
  .marked ⟨108,60,6,15,2,15,false,false⟩,
  .marked ⟨109,61,4,21,3,21,false,false⟩,
  .marked ⟨110,62,4,22,0,21,false,false⟩,
  .marked ⟨111,63,4,22,0,22,false,false⟩,
  .marked ⟨112,64,4,22,1,22,true,false⟩,
  .marked ⟨113,65,5,22,1,1,true,true⟩,
  .marked ⟨114,66,8,13,0,9,false,false⟩,
  .marked ⟨115,67,4,22,4,22,false,false⟩]

def b17 : Array Entry := #[
  .marked ⟨134,86,4,26,3,26,false,false⟩,
  .marked ⟨135,87,4,27,0,26,false,false⟩,
  .marked ⟨136,88,4,27,0,27,false,false⟩,
  .marked ⟨137,89,4,27,1,27,true,false⟩,
  .marked ⟨138,90,5,27,1,1,true,true⟩,
  .marked ⟨139,91,6,19,5,19,false,false⟩,
  .marked ⟨140,92,6,19,6,19,false,false⟩,
  .marked ⟨141,93,6,20,0,20,false,false⟩,
  .marked ⟨142,94,6,20,1,20,false,false⟩,
  .marked ⟨143,95,6,20,2,20,false,false⟩,
  .marked ⟨144,96,6,20,3,20,false,false⟩,
  .marked ⟨145,97,4,28,4,28,false,false⟩,
  .marked ⟨170,122,4,34,0,33,false,false⟩,
  .marked ⟨171,123,4,34,0,34,false,false⟩,
  .marked ⟨172,124,4,34,1,34,false,false⟩,
  .marked ⟨173,125,4,34,2,34,false,false⟩]

def b18 : Array Entry := #[
  .marked ⟨174,126,4,34,3,34,false,false⟩,
  .marked ⟨175,127,4,35,0,34,false,false⟩,
  .marked ⟨198,150,5,39,1,1,true,true⟩,
  .marked ⟨199,151,6,28,2,28,false,false⟩,
  .marked ⟨200,152,6,28,3,28,false,false⟩,
  .marked ⟨201,153,6,28,4,28,false,false⟩,
  .marked ⟨202,154,6,28,5,28,false,false⟩,
  .marked ⟨203,155,6,28,6,28,false,false⟩,
  .marked ⟨204,156,6,29,0,29,false,false⟩,
  .marked ⟨205,157,4,40,4,40,false,false⟩,
  .marked ⟨230,182,4,46,0,45,false,false⟩,
  .marked ⟨231,183,4,46,0,46,false,false⟩,
  .marked ⟨232,184,4,46,1,46,false,false⟩,
  .marked ⟨233,185,4,46,2,46,false,false⟩,
  .marked ⟨234,186,4,46,3,46,false,false⟩,
  .marked ⟨235,187,4,47,0,46,false,false⟩]

def b19 : Array Entry := #[
  .marked ⟨111,57,6,15,5,15,false,false⟩,
  .marked ⟨112,58,3,27,3,27,false,false⟩,
  .marked ⟨113,59,3,28,0,28,false,false⟩,
  .marked ⟨114,60,3,28,1,28,false,false⟩,
  .marked ⟨115,61,3,28,2,28,false,false⟩,
  .marked ⟨140,86,3,35,0,34,false,false⟩,
  .marked ⟨141,87,3,35,0,35,false,false⟩,
  .marked ⟨142,88,3,35,1,35,true,false⟩,
  .marked ⟨143,89,4,35,1,1,true,true⟩,
  .marked ⟨170,116,9,17,0,16,false,false⟩,
  .marked ⟨171,117,9,17,0,17,false,false⟩,
  .marked ⟨172,118,3,42,3,42,false,false⟩,
  .marked ⟨173,119,3,43,0,43,false,false⟩,
  .marked ⟨174,120,3,43,1,43,false,false⟩,
  .marked ⟨175,121,3,43,2,43,false,false⟩,
  .marked ⟨198,144,3,49,1,49,false,false⟩]

def b20 : Array Entry := #[
  .marked ⟨199,145,3,49,2,49,false,false⟩,
  .marked ⟨200,146,3,50,0,49,false,false⟩,
  .marked ⟨201,147,3,50,0,50,false,false⟩,
  .marked ⟨202,148,3,50,1,50,true,false⟩,
  .marked ⟨203,149,4,50,1,1,true,true⟩,
  .hom ⟨126,66,4,12,2,2,2,1,2⟩,
  .marked ⟨127,67,7,15,6,15,false,false⟩,
  .marked ⟨128,68,7,16,0,15,false,false⟩,
  .marked ⟨129,69,7,16,0,16,false,false⟩,
  .marked ⟨130,70,7,16,1,16,false,false⟩,
  .marked ⟨131,71,8,16,1,1,false,true⟩,
  .hom ⟨132,72,3,13,0,1,2,2,2⟩,
  .marked ⟨133,73,6,18,6,18,false,false⟩,
  .hom ⟨140,80,5,12,0,1,2,2,2⟩,
  .hom ⟨141,81,5,12,1,1,2,2,2⟩,
  .marked ⟨142,82,10,12,9,12,false,false⟩]

def b21 : Array Entry := #[
  .marked ⟨143,83,10,13,0,12,false,false⟩,
  .marked ⟨148,88,6,21,0,21,false,false⟩,
  .marked ⟨149,89,6,21,1,21,false,false⟩,
  .marked ⟨150,90,6,21,2,21,false,false⟩,
  .marked ⟨151,91,6,21,3,21,false,false⟩,
  .marked ⟨152,92,6,21,4,21,false,false⟩,
  .marked ⟨153,93,6,22,0,20,false,false⟩,
  .marked ⟨154,94,6,22,0,21,false,false⟩,
  .marked ⟨155,95,6,22,0,22,false,false⟩,
  .marked ⟨156,96,6,22,1,22,true,false⟩,
  .marked ⟨157,97,7,22,1,1,true,true⟩,
  .hom ⟨158,98,3,15,2,2,2,1,2⟩,
  .hom ⟨159,99,4,14,2,2,2,1,2⟩,
  .hom ⟨160,100,5,13,2,2,2,1,2⟩,
  .marked ⟨161,101,6,22,6,22,false,false⟩,
  .marked ⟨174,114,9,19,1,1,true,true⟩]

def b22 : Array Entry := #[
  .marked ⟨175,115,7,21,6,21,false,false⟩,
  .marked ⟨176,116,7,22,0,21,false,false⟩,
  .marked ⟨177,117,7,22,0,22,false,false⟩,
  .marked ⟨178,118,7,22,1,22,false,false⟩,
  .marked ⟨179,119,7,22,2,22,false,false⟩,
  .marked ⟨180,120,7,22,3,22,false,false⟩,
  .marked ⟨181,121,6,25,5,25,false,false⟩,
  .marked ⟨182,122,6,26,0,25,false,false⟩,
  .marked ⟨183,123,6,26,0,26,false,false⟩,
  .marked ⟨184,124,6,26,1,26,false,false⟩,
  .marked ⟨185,125,6,26,2,26,false,false⟩,
  .marked ⟨186,126,6,26,3,26,false,false⟩,
  .marked ⟨187,127,6,26,4,26,false,false⟩,
  .marked ⟨194,134,8,21,4,21,false,false⟩,
  .marked ⟨195,135,8,21,5,21,false,false⟩,
  .marked ⟨196,136,6,27,6,27,false,false⟩]

def b23 : Array Entry := #[
  .marked ⟨197,137,6,28,0,28,false,false⟩,
  .marked ⟨198,138,6,28,1,28,false,false⟩,
  .marked ⟨199,139,6,28,2,28,false,false⟩,
  .marked ⟨200,140,6,28,3,28,false,false⟩,
  .marked ⟨201,141,6,28,4,28,false,false⟩,
  .marked ⟨202,142,6,29,0,27,false,false⟩,
  .marked ⟨203,143,6,29,0,28,false,false⟩,
  .marked ⟨216,156,8,24,0,23,false,false⟩,
  .marked ⟨217,157,6,30,6,30,false,false⟩,
  .marked ⟨228,168,6,32,3,32,false,false⟩,
  .marked ⟨229,169,6,32,4,32,false,false⟩,
  .marked ⟨230,170,6,33,0,31,false,false⟩,
  .marked ⟨231,171,6,33,0,32,false,false⟩,
  .marked ⟨232,172,6,33,0,33,false,false⟩,
  .marked ⟨233,173,6,33,1,33,false,false⟩,
  .marked ⟨234,174,6,33,2,33,false,false⟩]

def b24 : Array Entry := #[
  .marked ⟨235,175,6,33,3,33,false,false⟩,
  .marked ⟨236,176,6,33,4,33,false,false⟩,
  .marked ⟨237,177,6,34,0,32,false,false⟩,
  .marked ⟨238,178,6,34,0,33,false,false⟩,
  .marked ⟨239,179,6,34,0,34,false,false⟩,
  .marked ⟨240,180,6,34,1,34,false,false⟩,
  .marked ⟨241,181,6,34,2,34,false,false⟩,
  .marked ⟨242,182,6,34,3,34,false,false⟩,
  .marked ⟨243,183,6,34,4,34,false,false⟩,
  .marked ⟨244,184,6,35,0,33,false,false⟩,
  .marked ⟨245,185,6,35,0,34,false,false⟩,
  .marked ⟨246,186,6,35,0,35,false,false⟩,
  .marked ⟨247,187,6,35,1,35,true,false⟩,
  .marked ⟨248,188,7,35,1,1,true,true⟩,
  .marked ⟨249,189,7,31,0,31,false,false⟩,
  .marked ⟨250,190,7,31,1,31,true,false⟩]

def b25 : Array Entry := #[
  .marked ⟨251,191,8,31,1,1,true,true⟩,
  .marked ⟨252,192,10,23,0,21,false,false⟩,
  .marked ⟨253,193,10,23,0,22,false,false⟩,
  .marked ⟨272,212,6,39,0,37,false,false⟩,
  .marked ⟨273,213,6,39,0,38,false,false⟩,
  .marked ⟨274,214,6,39,0,39,false,false⟩,
  .marked ⟨275,215,6,39,1,39,false,false⟩,
  .marked ⟨276,216,6,39,2,39,false,false⟩,
  .marked ⟨277,217,6,39,3,39,false,false⟩,
  .marked ⟨278,218,6,39,4,39,false,false⟩,
  .marked ⟨279,219,6,40,0,38,false,false⟩,
  .marked ⟨280,220,6,40,0,39,false,false⟩,
  .marked ⟨281,221,6,40,0,40,false,false⟩,
  .marked ⟨282,222,6,40,1,40,false,false⟩,
  .marked ⟨283,223,6,40,2,40,false,false⟩,
  .marked ⟨284,224,6,40,3,40,false,false⟩]

def b26 : Array Entry := #[
  .marked ⟨285,225,6,40,4,40,false,false⟩,
  .marked ⟨286,226,6,41,0,39,false,false⟩,
  .marked ⟨287,227,6,41,0,40,false,false⟩,
  .marked ⟨316,256,6,45,0,45,false,false⟩,
  .marked ⟨317,257,6,45,1,45,false,false⟩,
  .marked ⟨318,258,6,45,2,45,false,false⟩,
  .marked ⟨319,259,6,45,3,45,false,false⟩,
  .marked ⟨320,260,6,45,4,45,false,false⟩,
  .marked ⟨321,261,6,46,0,44,false,false⟩,
  .marked ⟨322,262,6,46,0,45,false,false⟩,
  .marked ⟨323,263,6,46,0,46,false,false⟩,
  .marked ⟨360,300,6,51,2,51,false,false⟩,
  .marked ⟨361,301,6,51,3,51,false,false⟩,
  .marked ⟨362,302,6,51,4,51,false,false⟩,
  .marked ⟨363,303,6,52,0,50,false,false⟩,
  .marked ⟨364,304,6,52,0,51,false,false⟩]

def b27 : Array Entry := #[
  .marked ⟨365,305,6,52,0,52,false,false⟩,
  .marked ⟨366,306,6,52,1,52,false,false⟩,
  .marked ⟨367,307,6,52,2,52,false,false⟩,
  .marked ⟨368,308,6,52,3,52,false,false⟩,
  .marked ⟨369,309,6,52,4,52,false,false⟩,
  .marked ⟨370,310,6,53,0,51,false,false⟩,
  .marked ⟨371,311,6,53,0,52,false,false⟩,
  .marked ⟨390,330,6,55,4,55,false,false⟩,
  .marked ⟨391,331,6,56,0,54,false,false⟩,
  .marked ⟨400,340,6,57,0,57,false,false⟩,
  .marked ⟨401,341,6,57,1,57,false,false⟩,
  .marked ⟨402,342,6,57,2,57,false,false⟩,
  .marked ⟨403,343,6,57,3,57,false,false⟩,
  .marked ⟨404,344,6,57,4,57,false,false⟩,
  .marked ⟨405,345,6,58,0,56,false,false⟩,
  .marked ⟨406,346,6,58,0,57,false,false⟩]

def b28 : Array Entry := #[
  .marked ⟨407,347,6,58,0,58,false,false⟩,
  .marked ⟨140,74,3,35,0,34,false,false⟩,
  .marked ⟨141,75,3,35,0,35,false,false⟩,
  .marked ⟨142,76,3,35,1,35,true,false⟩,
  .marked ⟨143,77,4,35,1,1,true,true⟩,
  .marked ⟨144,78,10,14,1,2,true,false⟩,
  .marked ⟨145,79,4,28,4,28,false,false⟩,
  .marked ⟨166,100,3,41,1,41,true,false⟩,
  .marked ⟨167,101,4,41,1,1,true,true⟩,
  .marked ⟨168,102,11,14,0,13,false,false⟩,
  .marked ⟨169,103,11,14,0,14,false,false⟩,
  .marked ⟨174,108,3,43,1,43,false,false⟩,
  .marked ⟨175,109,3,43,2,43,false,false⟩,
  .marked ⟨198,132,3,49,1,49,false,false⟩,
  .marked ⟨199,133,3,49,2,49,false,false⟩,
  .marked ⟨200,134,3,50,0,49,false,false⟩]

def b29 : Array Entry := #[
  .marked ⟨201,135,3,50,0,50,false,false⟩,
  .marked ⟨202,136,3,50,1,50,true,false⟩,
  .marked ⟨203,137,4,50,1,1,true,true⟩,
  .marked ⟨230,164,7,29,0,26,false,false⟩,
  .marked ⟨231,165,7,29,0,27,false,false⟩,
  .marked ⟨232,166,3,57,3,57,false,false⟩,
  .marked ⟨233,167,3,58,0,58,false,false⟩,
  .marked ⟨234,168,3,58,1,58,false,false⟩,
  .marked ⟨235,169,3,58,2,58,false,false⟩,
  .hom ⟨174,102,1,18,0,1,2,1,2⟩,
  .marked ⟨175,103,4,34,4,34,false,false⟩,
  .marked ⟨198,126,5,39,1,1,true,true⟩,
  .marked ⟨199,127,7,28,1,1,true,true⟩,
  .marked ⟨200,128,13,15,0,4,false,false⟩,
  .marked ⟨201,129,13,15,0,5,false,false⟩,
  .marked ⟨202,130,13,15,0,6,false,false⟩]

def b30 : Array Entry := #[
  .marked ⟨203,131,6,28,6,28,false,false⟩,
  .marked ⟨230,158,4,46,0,45,false,false⟩,
  .marked ⟨231,159,4,46,0,46,false,false⟩,
  .marked ⟨232,160,4,46,1,46,false,false⟩,
  .marked ⟨233,161,4,46,2,46,false,false⟩,
  .marked ⟨234,162,4,47,0,45,false,false⟩,
  .marked ⟨235,163,4,47,0,46,false,false⟩,
  .marked ⟨294,222,4,59,0,57,false,false⟩,
  .marked ⟨295,223,4,59,0,58,false,false⟩,
  .marked ⟨170,92,8,18,7,18,false,false⟩,
  .marked ⟨171,93,8,19,0,18,false,false⟩,
  .marked ⟨172,94,3,42,3,42,false,false⟩,
  .marked ⟨173,95,3,43,0,43,false,false⟩,
  .marked ⟨174,96,3,43,1,43,false,false⟩,
  .marked ⟨175,97,3,43,2,43,false,false⟩,
  .marked ⟨198,120,3,49,1,49,false,false⟩]

def b31 : Array Entry := #[
  .marked ⟨199,121,3,49,2,49,false,false⟩,
  .marked ⟨200,122,3,50,0,49,false,false⟩,
  .marked ⟨201,123,3,50,0,50,false,false⟩,
  .marked ⟨202,124,3,50,1,50,true,false⟩,
  .marked ⟨203,125,4,50,1,1,true,true⟩,
  .marked ⟨204,126,4,40,3,40,false,false⟩,
  .marked ⟨205,127,4,41,0,40,false,false⟩,
  .marked ⟨230,152,6,33,0,31,false,false⟩,
  .marked ⟨231,153,6,33,0,32,false,false⟩,
  .marked ⟨232,154,3,57,3,57,false,false⟩,
  .marked ⟨233,155,3,58,0,58,false,false⟩,
  .marked ⟨234,156,3,58,1,58,false,false⟩,
  .marked ⟨235,157,3,58,2,58,false,false⟩,
  .marked ⟨171,87,4,34,0,34,false,false⟩,
  .marked ⟨172,88,4,34,1,34,true,false⟩,
  .marked ⟨173,89,5,34,1,1,true,true⟩]

def b32 : Array Entry := #[
  .marked ⟨174,90,9,19,1,1,true,true⟩,
  .marked ⟨175,91,4,34,4,34,false,false⟩,
  .marked ⟨198,114,9,20,0,17,false,false⟩,
  .marked ⟨199,115,9,20,0,18,false,false⟩,
  .marked ⟨200,116,7,24,7,24,false,false⟩,
  .marked ⟨201,117,7,25,0,25,false,false⟩,
  .marked ⟨202,118,7,25,1,25,false,false⟩,
  .marked ⟨203,119,7,25,2,25,false,false⟩,
  .marked ⟨204,120,7,25,3,25,false,false⟩,
  .marked ⟨205,121,4,40,4,40,false,false⟩,
  .marked ⟨230,146,4,45,4,45,false,false⟩,
  .marked ⟨231,147,4,46,0,46,false,false⟩,
  .marked ⟨232,148,4,46,1,46,false,false⟩,
  .marked ⟨233,149,4,46,2,46,false,false⟩,
  .marked ⟨234,150,4,46,3,46,false,false⟩,
  .marked ⟨235,151,4,46,4,46,false,false⟩]

def b33 : Array Entry := #[
  .marked ⟨262,178,8,29,0,29,false,false⟩,
  .marked ⟨263,179,8,29,1,29,false,false⟩,
  .marked ⟨264,180,8,29,2,29,false,false⟩,
  .marked ⟨265,181,4,52,4,52,false,false⟩,
  .marked ⟨294,210,4,58,3,58,false,false⟩,
  .marked ⟨295,211,4,58,4,58,false,false⟩,
  .marked ⟨183,93,7,23,0,21,false,false⟩,
  .marked ⟨184,94,3,45,3,45,false,false⟩,
  .marked ⟨185,95,3,46,0,46,false,false⟩,
  .marked ⟨186,96,3,46,1,46,false,false⟩,
  .marked ⟨187,97,3,46,2,46,false,false⟩,
  .marked ⟨194,104,11,16,1,16,false,false⟩,
  .marked ⟨195,105,12,16,1,1,false,true⟩,
  .marked ⟨196,106,3,48,3,48,false,false⟩,
  .marked ⟨197,107,3,49,0,49,false,false⟩,
  .marked ⟨198,108,3,49,1,49,false,false⟩]

def b34 : Array Entry := #[
  .marked ⟨199,109,3,49,2,49,false,false⟩,
  .marked ⟨200,110,3,50,0,49,false,false⟩,
  .marked ⟨201,111,3,50,0,50,false,false⟩,
  .marked ⟨202,112,3,50,1,50,true,false⟩,
  .marked ⟨203,113,4,50,1,1,true,true⟩,
  .marked ⟨214,124,3,53,1,53,true,false⟩,
  .marked ⟨215,125,4,53,1,1,true,true⟩,
  .hom ⟨216,126,12,16,2,2,2,2,1⟩,
  .marked ⟨217,127,6,30,6,30,false,false⟩,
  .marked ⟨228,138,11,19,0,18,false,false⟩,
  .marked ⟨229,139,11,19,0,19,false,false⟩,
  .marked ⟨230,140,11,19,1,19,false,false⟩,
  .marked ⟨231,141,6,32,6,32,false,false⟩,
  .marked ⟨232,142,3,57,3,57,false,false⟩,
  .marked ⟨233,143,3,58,0,58,false,false⟩,
  .marked ⟨234,144,3,58,1,58,false,false⟩]

def b35 : Array Entry := #[
  .marked ⟨235,145,3,58,2,58,false,false⟩,
  .marked ⟨236,146,3,59,0,58,false,false⟩,
  .marked ⟨237,147,3,59,0,59,false,false⟩,
  .marked ⟨238,148,3,59,1,59,true,false⟩,
  .marked ⟨239,149,4,59,1,1,true,true⟩,
  .marked ⟨240,150,6,34,1,34,false,false⟩,
  .marked ⟨241,151,7,34,1,1,false,true⟩,
  .hom ⟨242,152,9,13,2,2,2,1,2⟩,
  .hom ⟨243,153,10,12,2,2,2,1,2⟩,
  .marked ⟨244,154,3,60,3,60,false,false⟩,
  .marked ⟨245,155,3,61,0,61,false,false⟩,
  .marked ⟨246,156,3,61,1,61,false,false⟩,
  .marked ⟨247,157,3,61,2,61,false,false⟩,
  .marked ⟨272,182,3,68,0,67,false,false⟩,
  .marked ⟨273,183,3,68,0,68,false,false⟩,
  .marked ⟨274,184,3,68,1,68,true,false⟩]

def b36 : Array Entry := #[
  .marked ⟨275,185,4,68,1,1,true,true⟩,
  .marked ⟨276,186,7,39,1,1,false,true⟩,
  .marked ⟨277,187,10,25,1,25,false,false⟩,
  .marked ⟨278,188,10,25,2,25,false,false⟩,
  .marked ⟨279,189,10,25,3,25,false,false⟩,
  .marked ⟨280,190,3,69,3,69,false,false⟩,
  .marked ⟨281,191,3,70,0,70,false,false⟩,
  .marked ⟨282,192,3,70,1,70,false,false⟩,
  .marked ⟨283,193,3,70,2,70,false,false⟩,
  .marked ⟨284,194,3,71,0,70,false,false⟩,
  .marked ⟨285,195,3,71,0,71,false,false⟩,
  .marked ⟨286,196,3,71,1,71,true,false⟩,
  .marked ⟨287,197,4,71,1,1,true,true⟩,
  .marked ⟨316,226,3,78,3,78,false,false⟩,
  .marked ⟨317,227,3,79,0,79,false,false⟩,
  .marked ⟨318,228,3,79,1,79,false,false⟩]

def b37 : Array Entry := #[
  .marked ⟨319,229,3,79,2,79,false,false⟩,
  .marked ⟨360,270,6,51,2,51,false,false⟩,
  .marked ⟨361,271,6,51,3,51,false,false⟩,
  .hom ⟨198,102,6,14,2,2,2,1,2⟩,
  .hom ⟨199,103,7,13,2,2,2,1,2⟩,
  .hom ⟨200,104,8,12,2,2,2,1,2⟩,
  .hom ⟨201,105,9,11,2,2,2,1,2⟩,
  .marked ⟨202,106,6,28,5,28,false,false⟩,
  .marked ⟨203,107,6,29,0,28,false,false⟩,
  .marked ⟨230,134,4,46,0,45,false,false⟩,
  .marked ⟨231,135,4,46,0,46,false,false⟩,
  .marked ⟨232,136,4,46,1,46,true,false⟩,
  .marked ⟨233,137,5,46,1,1,true,true⟩,
  .marked ⟨234,138,12,18,0,17,false,false⟩,
  .marked ⟨235,139,4,46,4,46,false,false⟩,
  .hom ⟨230,128,2,19,0,1,2,2,2⟩]

def b38 : Array Entry := #[
  .marked ⟨231,129,6,32,6,32,false,false⟩,
  .marked ⟨232,130,3,57,3,57,false,false⟩,
  .marked ⟨233,131,3,58,0,58,false,false⟩,
  .marked ⟨234,132,3,58,1,58,false,false⟩,
  .marked ⟨235,133,3,58,2,58,false,false⟩,
  .marked ⟨294,192,3,73,1,73,false,false⟩,
  .marked ⟨295,193,3,73,2,73,false,false⟩,
  .marked ⟨230,122,4,46,0,45,false,false⟩,
  .marked ⟨231,123,4,46,0,46,false,false⟩,
  .marked ⟨232,124,4,46,1,46,true,false⟩,
  .marked ⟨233,125,5,46,1,1,true,true⟩,
  .marked ⟨234,126,7,33,1,1,true,true⟩,
  .marked ⟨235,127,4,46,4,46,false,false⟩,
  .marked ⟨231,117,6,32,6,32,false,false⟩,
  .marked ⟨232,118,3,57,3,57,false,false⟩,
  .marked ⟨233,119,3,58,0,58,false,false⟩]

def b39 : Array Entry := #[
  .marked ⟨234,120,3,58,1,58,false,false⟩,
  .marked ⟨235,121,3,58,2,58,false,false⟩,
  .marked ⟨262,148,3,65,1,65,true,false⟩,
  .marked ⟨263,149,4,65,1,1,true,true⟩,
  .marked ⟨264,150,12,20,3,20,false,false⟩,
  .marked ⟨265,151,4,52,4,52,false,false⟩,
  .marked ⟨243,123,8,27,0,26,false,false⟩,
  .marked ⟨244,124,8,27,0,27,false,false⟩,
  .marked ⟨245,125,8,27,1,27,false,false⟩,
  .marked ⟨246,126,9,27,1,1,false,true⟩,
  .marked ⟨247,127,11,22,1,3,true,false⟩,
  .hom ⟨254,134,0,22,0,0,2,2,0⟩,
  .hom ⟨255,135,0,23,0,0,2,1,0⟩,
  .marked ⟨256,136,15,15,15,15,false,false⟩,
  .marked ⟨257,137,15,16,0,16,false,false⟩,
  .marked ⟨258,138,15,16,1,16,false,false⟩]

def b40 : Array Entry := #[
  .marked ⟨259,139,6,36,6,36,false,false⟩,
  .marked ⟨272,152,15,17,0,16,false,false⟩,
  .marked ⟨273,153,6,38,6,38,false,false⟩,
  .marked ⟨274,154,6,39,0,39,false,false⟩,
  .marked ⟨275,155,6,39,1,39,false,false⟩,
  .marked ⟨276,156,7,39,1,1,false,true⟩,
  .marked ⟨277,157,8,30,6,30,false,false⟩,
  .marked ⟨278,158,8,31,0,29,false,false⟩,
  .marked ⟨279,159,8,31,0,30,false,false⟩,
  .marked ⟨280,160,8,31,0,31,false,false⟩,
  .marked ⟨281,161,8,31,1,31,true,false⟩,
  .marked ⟨282,162,9,31,1,1,true,true⟩,
  .marked ⟨283,163,10,25,7,25,false,false⟩,
  .marked ⟨284,164,10,25,8,25,false,false⟩,
  .marked ⟨285,165,10,25,9,25,false,false⟩,
  .marked ⟨286,166,6,40,5,40,false,false⟩]

def b41 : Array Entry := #[
  .marked ⟨287,167,6,41,0,40,false,false⟩,
  .marked ⟨316,196,8,35,0,35,false,false⟩,
  .marked ⟨317,197,8,35,1,35,true,false⟩,
  .marked ⟨318,198,9,35,1,1,true,true⟩,
  .marked ⟨319,199,10,28,10,28,false,false⟩,
  .marked ⟨360,240,6,51,2,51,false,false⟩,
  .marked ⟨361,241,6,51,3,51,false,false⟩,
  .marked ⟨368,248,12,28,3,28,false,false⟩,
  .marked ⟨369,249,8,40,8,40,false,false⟩,
  .marked ⟨370,250,8,41,0,41,false,false⟩,
  .marked ⟨371,251,6,52,6,52,false,false⟩,
  .marked ⟨390,270,8,43,2,43,false,false⟩,
  .marked ⟨391,271,6,55,5,55,false,false⟩,
  .marked ⟨400,280,6,57,0,57,false,false⟩,
  .marked ⟨401,281,6,57,1,57,true,false⟩,
  .marked ⟨402,282,7,57,1,1,true,true⟩]

def b42 : Array Entry := #[
  .marked ⟨403,283,8,45,0,42,false,false⟩,
  .marked ⟨448,328,6,64,0,63,false,false⟩,
  .marked ⟨449,329,6,64,0,64,false,false⟩,
  .marked ⟨450,330,6,64,1,64,false,false⟩,
  .marked ⟨451,331,6,64,2,64,false,false⟩,
  .marked ⟨466,346,8,52,0,49,false,false⟩,
  .marked ⟨467,347,8,52,0,50,false,false⟩,
  .marked ⟨468,348,8,52,0,51,false,false⟩,
  .marked ⟨469,349,6,66,6,66,false,false⟩,
  .marked ⟨538,418,6,77,0,75,false,false⟩,
  .marked ⟨539,419,6,77,0,76,false,false⟩,
  .marked ⟨580,460,6,83,0,81,false,false⟩,
  .marked ⟨581,461,6,83,0,82,false,false⟩,
  .marked ⟨610,490,6,87,0,87,false,false⟩,
  .marked ⟨611,491,6,87,1,87,false,false⟩,
  .marked ⟨830,710,6,119,0,115,false,false⟩]

def b43 : Array Entry := #[
  .marked ⟨831,711,6,119,0,116,false,false⟩,
  .marked ⟨832,712,6,119,0,117,false,false⟩,
  .marked ⟨833,713,6,119,0,118,false,false⟩,
  .marked ⟨262,136,3,65,1,65,true,false⟩,
  .marked ⟨263,137,4,65,1,1,true,true⟩,
  .marked ⟨264,138,11,22,0,21,false,false⟩,
  .marked ⟨265,139,4,52,4,52,false,false⟩,
  .marked ⟨316,166,3,78,3,78,false,false⟩,
  .marked ⟨317,167,3,79,0,79,false,false⟩,
  .marked ⟨318,168,3,79,1,79,false,false⟩,
  .marked ⟨319,169,3,79,2,79,false,false⟩,
  .marked ⟨360,210,6,51,2,51,false,false⟩,
  .marked ⟨361,211,6,51,3,51,false,false⟩,
  .marked ⟨368,218,3,92,0,91,false,false⟩,
  .marked ⟨369,219,3,92,0,92,false,false⟩,
  .marked ⟨370,220,3,92,1,92,true,false⟩]

def b44 : Array Entry := #[
  .marked ⟨371,221,4,92,1,1,true,true⟩,
  .marked ⟨390,240,3,97,1,97,false,false⟩,
  .marked ⟨391,241,3,97,2,97,false,false⟩,
  .marked ⟨400,250,3,99,3,99,false,false⟩,
  .marked ⟨401,251,3,100,0,100,false,false⟩,
  .marked ⟨402,252,3,100,1,100,false,false⟩,
  .marked ⟨403,253,3,100,2,100,false,false⟩,
  .marked ⟨404,254,3,101,0,100,false,false⟩,
  .marked ⟨405,255,3,101,0,101,false,false⟩,
  .marked ⟨406,256,3,101,1,101,true,false⟩,
  .marked ⟨407,257,4,101,1,1,true,true⟩,
  .marked ⟨448,298,3,111,3,111,false,false⟩,
  .marked ⟨449,299,3,112,0,112,false,false⟩,
  .marked ⟨450,300,3,112,1,112,false,false⟩,
  .marked ⟨451,301,3,112,2,112,false,false⟩,
  .marked ⟨452,302,3,113,0,112,false,false⟩]

def b45 : Array Entry := #[
  .marked ⟨453,303,3,113,0,113,false,false⟩,
  .marked ⟨454,304,3,113,1,113,true,false⟩,
  .marked ⟨455,305,4,113,1,1,true,true⟩,
  .marked ⟨456,306,12,35,0,35,false,false⟩,
  .marked ⟨457,307,12,35,1,35,true,false⟩,
  .marked ⟨458,308,13,35,1,1,true,true⟩,
  .marked ⟨459,309,8,50,8,50,false,false⟩,
  .marked ⟨460,310,3,114,3,114,false,false⟩,
  .marked ⟨461,311,3,115,0,115,false,false⟩,
  .marked ⟨462,312,3,115,1,115,false,false⟩,
  .marked ⟨463,313,3,115,2,115,false,false⟩,
  .marked ⟨464,314,3,116,0,115,false,false⟩,
  .marked ⟨465,315,3,116,0,116,false,false⟩,
  .marked ⟨466,316,3,116,1,116,true,false⟩,
  .marked ⟨467,317,4,116,1,1,true,true⟩,
  .marked ⟨468,318,8,52,0,51,false,false⟩]

def b46 : Array Entry := #[
  .marked ⟨469,319,6,66,6,66,false,false⟩,
  .marked ⟨494,344,7,61,5,61,false,false⟩,
  .marked ⟨495,345,7,61,6,61,false,false⟩,
  .marked ⟨496,346,3,123,3,123,false,false⟩,
  .marked ⟨497,347,3,124,0,124,false,false⟩,
  .marked ⟨580,430,3,144,3,144,false,false⟩,
  .marked ⟨581,431,3,145,0,145,false,false⟩,
  .marked ⟨368,188,7,46,0,45,false,false⟩,
  .marked ⟨369,189,7,46,0,46,false,false⟩,
  .marked ⟨370,190,7,46,1,46,true,false⟩,
  .marked ⟨371,191,6,52,6,52,false,false⟩,
  .hom ⟨390,210,10,18,2,2,2,1,2⟩,
  .marked ⟨391,211,7,48,6,48,false,false⟩,
  .marked ⟨400,220,6,57,0,57,false,false⟩,
  .marked ⟨401,221,6,57,1,57,true,false⟩,
  .marked ⟨402,222,7,57,1,1,true,true⟩]

def b47 : Array Entry := #[
  .marked ⟨403,223,12,31,0,30,false,false⟩,
  .marked ⟨448,268,6,64,0,63,false,false⟩,
  .marked ⟨449,269,6,64,0,64,false,false⟩,
  .marked ⟨450,270,6,64,1,64,false,false⟩,
  .marked ⟨451,271,7,64,1,1,false,true⟩,
  .marked ⟨466,286,7,58,1,58,true,false⟩,
  .marked ⟨467,287,8,58,1,1,true,true⟩,
  .marked ⟨468,288,10,42,5,42,false,false⟩,
  .marked ⟨469,289,6,66,6,66,false,false⟩,
  .marked ⟨492,312,12,37,10,37,false,false⟩,
  .marked ⟨493,313,12,37,11,37,false,false⟩,
  .marked ⟨580,400,16,34,1,34,false,false⟩,
  .marked ⟨581,401,6,82,6,82,false,false⟩,
  .marked ⟨610,430,6,87,0,87,false,false⟩,
  .marked ⟨611,431,6,87,1,87,true,false⟩,
  .marked ⟨830,650,6,118,3,118,false,false⟩]

def b48 : Array Entry := #[
  .marked ⟨831,651,6,118,4,118,false,false⟩,
  .marked ⟨832,652,6,118,5,118,false,false⟩,
  .marked ⟨833,653,6,119,0,118,false,false⟩,
  .marked ⟨423,213,7,53,0,51,false,false⟩,
  .marked ⟨424,214,3,105,3,105,false,false⟩,
  .marked ⟨425,215,3,106,0,106,false,false⟩,
  .marked ⟨426,216,3,106,1,106,false,false⟩,
  .marked ⟨427,217,3,106,2,106,false,false⟩,
  .marked ⟨428,218,3,107,0,106,false,false⟩,
  .marked ⟨429,219,3,107,0,107,false,false⟩,
  .marked ⟨430,220,3,107,1,107,true,false⟩,
  .marked ⟨431,221,4,107,1,1,true,true⟩,
  .marked ⟨432,222,11,39,1,1,true,true⟩,
  .marked ⟨433,223,11,36,0,36,false,false⟩,
  .marked ⟨434,224,11,36,1,36,false,false⟩,
  .marked ⟨435,225,12,36,1,1,false,true⟩]

def b49 : Array Entry := #[
  .marked ⟨436,226,3,108,3,108,false,false⟩,
  .marked ⟨437,227,3,109,0,109,false,false⟩,
  .hom ⟨446,236,6,24,0,1,2,2,2⟩,
  .hom ⟨447,237,6,24,1,1,2,2,2⟩,
  .marked ⟨448,238,3,111,3,111,false,false⟩,
  .marked ⟨449,239,3,112,0,112,false,false⟩,
  .marked ⟨450,240,3,112,1,112,false,false⟩,
  .marked ⟨451,241,3,112,2,112,false,false⟩,
  .marked ⟨466,256,3,116,1,116,true,false⟩,
  .marked ⟨467,257,4,116,1,1,true,true⟩,
  .marked ⟨468,258,11,39,0,38,false,false⟩,
  .marked ⟨469,259,11,39,0,39,false,false⟩,
  .marked ⟨470,260,11,39,1,39,true,false⟩,
  .marked ⟨471,261,7,58,6,58,false,false⟩,
  .marked ⟨472,262,3,117,3,117,false,false⟩,
  .marked ⟨473,263,3,118,0,118,false,false⟩]

def b50 : Array Entry := #[
  .marked ⟨504,294,19,25,3,25,false,false⟩,
  .marked ⟨505,295,20,25,1,3,true,false⟩,
  .marked ⟨506,296,21,23,0,22,false,false⟩,
  .marked ⟨507,297,21,23,0,23,false,false⟩,
  .marked ⟨508,298,3,126,3,126,false,false⟩,
  .marked ⟨509,299,3,127,0,127,false,false⟩,
  .marked ⟨510,300,3,127,1,127,false,false⟩,
  .marked ⟨511,301,3,127,2,127,false,false⟩,
  .marked ⟨512,302,3,128,0,127,false,false⟩,
  .marked ⟨513,303,3,128,0,128,false,false⟩,
  .marked ⟨514,304,3,128,1,128,true,false⟩,
  .marked ⟨515,305,4,128,1,1,true,true⟩,
  .marked ⟨516,306,8,64,2,1,false,true⟩,
  .marked ⟨517,307,10,46,10,46,false,false⟩,
  .marked ⟨548,338,3,137,0,136,false,false⟩,
  .marked ⟨549,339,3,137,0,137,false,false⟩]

def b51 : Array Entry := #[
  .marked ⟨550,340,3,137,1,137,true,false⟩,
  .marked ⟨551,341,4,137,1,1,true,true⟩,
  .marked ⟨552,342,8,61,2,61,false,false⟩,
  .marked ⟨553,343,9,61,1,2,true,false⟩,
  .marked ⟨554,344,19,29,1,1,true,true⟩,
  .hom ⟨555,345,18,21,2,1,1,2,2⟩,
  .marked ⟨556,346,3,138,3,138,false,false⟩,
  .marked ⟨557,347,3,139,0,139,false,false⟩,
  .marked ⟨558,348,3,139,1,139,false,false⟩,
  .marked ⟨559,349,3,139,2,139,false,false⟩,
  .marked ⟨574,364,3,143,1,143,true,false⟩,
  .marked ⟨575,365,4,143,1,1,true,true⟩,
  .marked ⟨576,366,11,48,0,47,false,false⟩,
  .marked ⟨577,367,11,48,0,48,false,false⟩,
  .marked ⟨578,368,11,48,1,48,false,false⟩,
  .marked ⟨579,369,12,48,1,1,false,true⟩]

def b52 : Array Entry := #[
  .marked ⟨580,370,3,144,3,144,false,false⟩,
  .marked ⟨581,371,3,145,0,145,false,false⟩,
  .marked ⟨582,372,3,145,1,145,false,false⟩,
  .marked ⟨583,373,3,145,2,145,false,false⟩,
  .marked ⟨602,392,18,31,12,31,false,false⟩,
  .marked ⟨603,393,8,66,8,66,false,false⟩,
  .marked ⟨604,394,3,150,3,150,false,false⟩,
  .marked ⟨605,395,3,151,0,151,false,false⟩,
  .marked ⟨606,396,3,151,1,151,false,false⟩,
  .marked ⟨607,397,3,151,2,151,false,false⟩,
  .marked ⟨608,398,3,152,0,151,false,false⟩,
  .marked ⟨609,399,3,152,0,152,false,false⟩,
  .marked ⟨610,400,3,152,1,152,true,false⟩,
  .marked ⟨611,401,4,152,1,1,true,true⟩,
  .marked ⟨628,418,3,156,3,156,false,false⟩,
  .marked ⟨629,419,3,157,0,157,false,false⟩]

def b53 : Array Entry := #[
  .marked ⟨642,432,3,160,1,160,false,false⟩,
  .marked ⟨643,433,3,160,2,160,false,false⟩,
  .marked ⟨644,434,3,161,0,160,false,false⟩,
  .marked ⟨645,435,3,161,0,161,false,false⟩,
  .marked ⟨646,436,3,161,1,161,true,false⟩,
  .marked ⟨647,437,4,161,1,1,true,true⟩,
  .marked ⟨648,438,8,72,0,71,false,false⟩,
  .marked ⟨649,439,8,72,0,72,false,false⟩,
  .marked ⟨712,502,3,177,3,177,false,false⟩,
  .marked ⟨713,503,3,178,0,178,false,false⟩,
  .marked ⟨724,514,3,180,3,180,false,false⟩,
  .marked ⟨725,515,3,181,0,181,false,false⟩,
  .marked ⟨726,516,3,181,1,181,false,false⟩,
  .marked ⟨727,517,3,181,2,181,false,false⟩,
  .marked ⟨728,518,3,182,0,181,false,false⟩,
  .marked ⟨729,519,3,182,0,182,false,false⟩]

def b54 : Array Entry := #[
  .marked ⟨730,520,3,182,1,182,true,false⟩,
  .marked ⟨731,521,4,182,1,1,true,true⟩,
  .marked ⟨760,550,3,189,3,189,false,false⟩,
  .marked ⟨761,551,3,190,0,190,false,false⟩,
  .marked ⟨762,552,3,190,1,190,false,false⟩,
  .marked ⟨763,553,3,190,2,190,false,false⟩,
  .marked ⟨764,554,3,191,0,190,false,false⟩,
  .marked ⟨765,555,3,191,0,191,false,false⟩,
  .marked ⟨766,556,3,191,1,191,true,false⟩,
  .marked ⟨767,557,4,191,1,1,true,true⟩,
  .marked ⟨832,622,3,207,3,207,false,false⟩,
  .marked ⟨833,623,3,208,0,208,false,false⟩,
  .marked ⟨834,624,3,208,1,208,false,false⟩,
  .marked ⟨835,625,3,208,2,208,false,false⟩,
  .marked ⟨836,626,3,209,0,208,false,false⟩,
  .marked ⟨837,627,3,209,0,209,false,false⟩]

def b55 : Array Entry := #[
  .marked ⟨838,628,3,209,1,209,true,false⟩,
  .marked ⟨839,629,4,209,1,1,true,false⟩,
  .marked ⟨840,630,8,93,2,93,false,false⟩,
  .marked ⟨841,631,8,93,3,93,false,false⟩,
  .marked ⟨494,254,10,44,9,44,false,false⟩,
  .marked ⟨495,255,10,45,0,44,false,false⟩,
  .marked ⟨496,256,10,45,0,45,false,false⟩,
  .marked ⟨497,257,6,70,6,70,false,false⟩,
  .hom ⟨580,340,6,34,2,1,2,1,1⟩,
  .marked ⟨581,341,6,82,6,82,false,false⟩,
  .marked ⟨610,370,6,87,0,87,false,false⟩,
  .marked ⟨611,371,6,87,1,87,true,false⟩,
  .marked ⟨612,372,7,87,1,1,true,true⟩,
  .marked ⟨613,373,12,47,1,47,true,false⟩,
  .marked ⟨614,374,13,47,1,1,true,true⟩,
  .marked ⟨615,375,13,43,12,43,false,false⟩]

def b56 : Array Entry := #[
  .marked ⟨616,376,6,87,6,87,false,false⟩,
  .marked ⟨617,377,6,88,0,88,false,false⟩,
  .marked ⟨618,378,6,88,1,88,false,false⟩,
  .marked ⟨619,379,6,88,2,88,false,false⟩,
  .marked ⟨620,380,6,88,3,88,false,false⟩,
  .marked ⟨621,381,6,88,4,88,false,false⟩,
  .marked ⟨622,382,6,89,0,87,false,false⟩,
  .marked ⟨623,383,6,89,0,88,false,false⟩,
  .marked ⟨670,430,17,39,5,1,false,false⟩,
  .marked ⟨671,431,10,60,10,60,false,false⟩,
  .marked ⟨832,592,6,119,0,117,false,false⟩,
  .marked ⟨833,593,6,119,0,118,false,false⟩,
  .marked ⟨580,310,3,144,3,144,false,false⟩,
  .marked ⟨581,311,3,145,0,145,false,false⟩,
  .marked ⟨610,340,3,152,1,152,true,false⟩,
  .marked ⟨611,341,4,152,1,1,true,true⟩]

def b57 : Array Entry := #[
  .marked ⟨612,342,7,87,1,1,true,true⟩,
  .marked ⟨613,343,13,43,13,40,false,false⟩,
  .marked ⟨614,344,13,44,0,41,false,false⟩,
  .marked ⟨615,345,10,55,9,55,false,false⟩,
  .marked ⟨616,346,3,153,3,153,false,false⟩,
  .marked ⟨617,347,3,154,0,154,false,false⟩,
  .marked ⟨618,348,3,154,1,154,false,false⟩,
  .marked ⟨619,349,3,154,2,154,false,false⟩,
  .marked ⟨620,350,3,155,0,154,false,false⟩,
  .marked ⟨621,351,3,155,0,155,false,false⟩,
  .marked ⟨622,352,3,155,1,155,true,false⟩,
  .marked ⟨623,353,4,155,1,1,true,true⟩,
  .marked ⟨832,562,3,207,3,207,false,false⟩,
  .marked ⟨833,563,3,208,0,208,false,false⟩,
  .marked ⟨610,310,6,87,0,87,false,false⟩,
  .marked ⟨611,311,6,87,1,87,true,false⟩]

def b58 : Array Entry := #[
  .marked ⟨678,378,25,26,1,26,false,false⟩,
  .marked ⟨679,379,6,96,6,96,false,false⟩,
  .marked ⟨830,530,6,118,3,118,false,false⟩,
  .marked ⟨831,531,6,118,4,118,false,false⟩,
  .marked ⟨832,532,6,118,5,118,false,false⟩,
  .marked ⟨833,533,6,118,6,118,false,false⟩,
  .marked ⟨678,348,3,169,1,169,false,false⟩,
  .marked ⟨679,349,3,169,2,169,false,false⟩,
  .marked ⟨832,502,3,207,3,207,false,false⟩,
  .marked ⟨833,503,3,208,0,208,false,false⟩,
  .marked ⟨832,472,15,52,0,51,false,false⟩,
  .marked ⟨833,473,6,118,6,118,false,false⟩,
  .marked ⟨830,440,11,75,0,4,false,false⟩,
  .marked ⟨831,441,6,118,4,118,false,false⟩,
  .marked ⟨832,442,3,207,3,207,false,false⟩,
  .marked ⟨833,443,3,208,0,208,false,false⟩]

def b59 : Array Entry := #[
  .marked ⟨864,444,23,36,0,35,false,false⟩,
  .marked ⟨865,445,16,50,14,50,false,false⟩,
  .marked ⟨866,446,16,51,0,49,false,false⟩,
  .marked ⟨867,447,16,51,0,50,false,false⟩,
  .marked ⟨868,448,16,51,0,51,false,false⟩,
  .marked ⟨869,449,10,78,10,78,false,false⟩,
  .marked ⟨896,476,27,33,1,3,true,false⟩,
  .marked ⟨897,477,22,38,22,38,false,false⟩,
  .marked ⟨898,478,22,39,0,39,false,false⟩,
  .marked ⟨899,479,22,39,1,39,false,false⟩,
  .marked ⟨910,490,8,101,0,101,false,false⟩,
  .marked ⟨911,491,8,101,1,101,true,false⟩,
  .marked ⟨912,492,9,101,1,1,true,true⟩,
  .marked ⟨913,493,10,82,10,82,false,false⟩,
  .marked ⟨974,554,12,75,0,73,false,false⟩,
  .marked ⟨975,555,12,75,0,74,false,false⟩]

def b60 : Array Entry := #[
  .marked ⟨976,556,7,121,7,121,false,false⟩,
  .marked ⟨977,557,7,122,0,122,false,false⟩,
  .marked ⟨978,558,7,122,1,122,false,false⟩,
  .marked ⟨979,559,8,122,1,1,false,true⟩,
  .marked ⟨1026,606,7,128,1,128,true,false⟩,
  .marked ⟨1027,607,8,128,1,1,true,true⟩,
  .marked ⟨1058,638,10,96,1,96,true,false⟩,
  .marked ⟨1059,639,11,96,1,1,true,true⟩,
  .marked ⟨1060,640,12,81,6,81,false,false⟩,
  .marked ⟨1061,641,12,81,7,81,false,false⟩,
  .marked ⟨1062,642,12,82,0,77,false,false⟩,
  .marked ⟨1063,643,12,82,0,78,false,false⟩,
  .marked ⟨1064,644,12,82,0,79,false,false⟩,
  .marked ⟨1065,645,10,96,8,96,false,false⟩,
  .marked ⟨1066,646,10,97,0,95,false,false⟩,
  .marked ⟨1067,647,10,97,0,96,false,false⟩]

def b61 : Array Entry := #[
  .marked ⟨1108,688,8,123,0,123,false,false⟩,
  .marked ⟨1109,689,8,123,1,123,true,false⟩,
  .marked ⟨1110,690,9,123,1,1,true,true⟩,
  .marked ⟨1111,691,7,138,6,138,false,false⟩,
  .marked ⟨1236,816,8,137,2,137,false,false⟩,
  .marked ⟨1237,817,9,137,1,2,true,false⟩,
  .marked ⟨1238,818,10,112,5,112,false,false⟩,
  .marked ⟨1239,819,10,112,6,112,false,false⟩,
  .marked ⟨1240,820,7,154,7,154,false,false⟩,
  .marked ⟨1241,821,7,155,0,155,false,false⟩,
  .marked ⟨1296,876,8,143,8,143,false,false⟩,
  .marked ⟨1297,877,8,144,0,144,false,false⟩,
  .marked ⟨1298,878,8,144,1,144,false,false⟩,
  .marked ⟨1299,879,8,144,2,144,false,false⟩,
  .marked ⟨1300,880,8,144,3,144,false,false⟩,
  .marked ⟨1301,881,8,144,4,144,false,false⟩]

def b62 : Array Entry := #[
  .marked ⟨1302,882,8,144,5,144,false,false⟩,
  .marked ⟨1303,883,7,162,6,162,false,false⟩,
  .marked ⟨1304,884,7,163,0,162,false,false⟩,
  .marked ⟨1305,885,7,163,0,163,false,false⟩,
  .marked ⟨1306,886,7,163,1,163,false,false⟩,
  .marked ⟨1307,887,7,163,2,163,false,false⟩,
  .marked ⟨1308,888,7,163,3,163,false,false⟩,
  .marked ⟨1309,889,7,163,4,163,false,false⟩,
  .marked ⟨1310,890,7,163,5,163,false,false⟩,
  .marked ⟨1311,891,7,164,0,162,false,false⟩,
  .marked ⟨1312,892,7,164,0,163,false,false⟩,
  .marked ⟨1313,893,7,164,0,164,false,false⟩,
  .marked ⟨1378,958,7,172,1,172,false,false⟩,
  .marked ⟨1379,959,7,172,2,172,false,false⟩,
  .marked ⟨1380,960,7,172,3,172,false,false⟩,
  .marked ⟨1381,961,7,172,4,172,false,false⟩]

def b63 : Array Entry := #[
  .marked ⟨1382,962,7,173,0,170,false,false⟩,
  .marked ⟨1383,963,7,173,0,171,false,false⟩,
  .marked ⟨1384,964,7,173,0,172,false,false⟩,
  .marked ⟨1385,965,7,173,0,173,false,false⟩,
  .marked ⟨1386,966,7,173,1,173,false,false⟩,
  .marked ⟨1387,967,8,173,1,1,false,true⟩,
  .marked ⟨1622,1202,12,125,0,121,false,false⟩,
  .marked ⟨1623,1203,12,125,0,122,false,false⟩,
  .marked ⟨1624,1204,12,125,0,123,false,false⟩,
  .marked ⟨1625,1205,12,125,0,124,false,false⟩,
  .marked ⟨1626,1206,12,125,0,125,false,false⟩,
  .marked ⟨1627,1207,10,147,9,147,false,false⟩,
  .marked ⟨1628,1208,10,148,0,147,false,false⟩,
  .marked ⟨1629,1209,8,180,8,180,false,false⟩,
  .marked ⟨1630,1210,8,181,0,181,false,false⟩,
  .marked ⟨1631,1211,8,181,1,181,false,false⟩]

def b64 : Array Entry := #[
  .marked ⟨1632,1212,9,181,1,1,false,true⟩,
  .marked ⟨1633,1213,10,148,4,148,false,false⟩,
  .marked ⟨1780,1360,7,222,3,222,false,false⟩,
  .marked ⟨1781,1361,7,222,4,222,false,false⟩,
  .marked ⟨1296,666,19,64,15,64,false,false⟩,
  .marked ⟨1297,667,10,117,9,117,false,false⟩,
  .marked ⟨1298,668,10,118,0,117,false,false⟩,
  .marked ⟨1299,669,10,118,0,118,false,false⟩,
  .marked ⟨1300,670,3,324,3,324,false,false⟩,
  .marked ⟨1301,671,3,325,0,325,false,false⟩,
  .marked ⟨1302,672,3,325,1,325,false,false⟩,
  .marked ⟨1303,673,3,325,2,325,false,false⟩,
  .marked ⟨1304,674,3,326,0,325,false,false⟩,
  .marked ⟨1305,675,3,326,0,326,false,false⟩,
  .marked ⟨1306,676,3,326,1,326,true,false⟩,
  .marked ⟨1307,677,4,326,1,1,true,true⟩]

def b65 : Array Entry := #[
  .marked ⟨1308,678,11,109,0,108,false,false⟩,
  .marked ⟨1309,679,11,109,0,109,false,false⟩,
  .marked ⟨1310,680,11,109,1,109,true,false⟩,
  .marked ⟨1311,681,7,163,6,163,false,false⟩,
  .marked ⟨1312,682,3,327,3,327,false,false⟩,
  .marked ⟨1313,683,3,328,0,328,false,false⟩,
  .marked ⟨1382,752,7,172,5,172,false,false⟩,
  .marked ⟨1383,753,7,172,6,172,false,false⟩,
  .marked ⟨1384,754,3,345,3,345,false,false⟩,
  .marked ⟨1385,755,3,346,0,346,false,false⟩,
  .marked ⟨1386,756,3,346,1,346,false,false⟩,
  .marked ⟨1387,757,3,346,2,346,false,false⟩,
  .marked ⟨1622,992,12,125,0,121,false,false⟩,
  .marked ⟨1623,993,12,125,0,122,false,false⟩,
  .marked ⟨1624,994,3,405,3,405,false,false⟩,
  .marked ⟨1625,995,3,406,0,406,false,false⟩]

def b66 : Array Entry := #[
  .marked ⟨1626,996,3,406,1,406,false,false⟩,
  .marked ⟨1627,997,3,406,2,406,false,false⟩,
  .marked ⟨1628,998,3,407,0,406,false,false⟩,
  .marked ⟨1629,999,3,407,0,407,false,false⟩,
  .marked ⟨1630,1000,3,407,1,407,true,false⟩,
  .marked ⟨1631,1001,4,407,1,1,true,true⟩,
  .marked ⟨1632,1002,11,135,11,135,false,false⟩,
  .marked ⟨1633,1003,11,136,0,136,false,false⟩,
  .marked ⟨1634,1004,11,136,1,136,false,false⟩,
  .marked ⟨1635,1005,11,136,2,136,false,false⟩,
  .marked ⟨1636,1006,3,408,3,408,false,false⟩,
  .marked ⟨1637,1007,3,409,0,409,false,false⟩,
  .marked ⟨1638,1008,3,409,1,409,false,false⟩,
  .marked ⟨1639,1009,3,409,2,409,false,false⟩,
  .marked ⟨2298,1248,3,574,1,574,false,false⟩,
  .marked ⟨2299,1249,3,574,2,574,false,false⟩]

def block : Nat → Array Entry
  | 0 => b0
  | 1 => b1
  | 2 => b2
  | 3 => b3
  | 4 => b4
  | 5 => b5
  | 6 => b6
  | 7 => b7
  | 8 => b8
  | 9 => b9
  | 10 => b10
  | 11 => b11
  | 12 => b12
  | 13 => b13
  | 14 => b14
  | 15 => b15
  | 16 => b16
  | 17 => b17
  | 18 => b18
  | 19 => b19
  | 20 => b20
  | 21 => b21
  | 22 => b22
  | 23 => b23
  | 24 => b24
  | 25 => b25
  | 26 => b26
  | 27 => b27
  | 28 => b28
  | 29 => b29
  | 30 => b30
  | 31 => b31
  | 32 => b32
  | 33 => b33
  | 34 => b34
  | 35 => b35
  | 36 => b36
  | 37 => b37
  | 38 => b38
  | 39 => b39
  | 40 => b40
  | 41 => b41
  | 42 => b42
  | 43 => b43
  | 44 => b44
  | 45 => b45
  | 46 => b46
  | 47 => b47
  | 48 => b48
  | 49 => b49
  | 50 => b50
  | 51 => b51
  | 52 => b52
  | 53 => b53
  | 54 => b54
  | 55 => b55
  | 56 => b56
  | 57 => b57
  | 58 => b58
  | 59 => b59
  | 60 => b60
  | 61 => b61
  | 62 => b62
  | 63 => b63
  | 64 => b64
  | 65 => b65
  | 66 => b66
  | _ => #[]

def entryAt (i : Nat) : Entry := (block (i/16))[i%16]!

def find (key : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | n+1, lo, hi =>
    if lo < hi then
      let mid := (lo+hi)/2
      let w := entryAt mid
      if (colors w-avoided w)*4096+colors w < key then find key n (mid+1) hi
      else find key n lo mid
    else lo

def lookup (g c : Nat) := find (g*4096+c) 12 0 1072

def validAt (g c : Nat) : Bool :=
  let i := lookup g c
  decide (i<1072 ∧ colors (entryAt i)=c ∧ avoided (entryAt i)+g=c)

end EricksonInterior.Residual
