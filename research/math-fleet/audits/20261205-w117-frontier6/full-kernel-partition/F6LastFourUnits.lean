import F6HintedRows
namespace Green17FastPropagation.F6.Hinted.FrontierSixTerminalUnits
open Green17FastPropagation Green17FastPropagation.F6
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def unit22536Guard : List Lit := [(271,false), (275,true), (259,true), (246,false), (252,true), (210,true), (237,false), (233,false), (241,false), (257,true), (242,true), (253,true), (235,false), (234,true), (221,false), (223,false)]

theorem unit22536 : Excluded unit22536Guard :=
  exclude_tree _ (.leaf 23 147238123240268195484409004083009298340697203191354264054275661054213513137792952097559881086285414644706535398269926426441178171028051394076072951192375810093288037356097) (by decide +kernel)

def unit24770Guard : List Lit := [(275,true), (259,true), (252,true), (237,false), (233,false), (241,false), (249,false), (253,true), (239,false), (235,false), (242,true), (227,false), (223,false), (221,false), (216,true), (230,false)]

theorem unit24770 : Excluded unit24770Guard :=
  exclude_tree _ (.leaf 18 332587448622201486007651162092078356588523648812512229860743901716784241981244431770332004590124221068144600987347586166130762388033) (by decide +kernel)

def unit27359Guard : List Lit := [(252,true), (218,false), (210,true), (221,false), (217,true), (239,true), (223,true), (201,true), (215,false), (206,false), (191,false), (188,false)]

theorem unit27359 : Excluded unit27359Guard :=
  exclude_tree _ (.leaf 13 89011229551444744236516588087801447954703390921244375755380645508711903600190398101888802428801) (by decide +kernel)

def unit27809Guard : List Lit := [(269,false), (275,true), (259,true), (248,false), (252,true), (210,true), (237,false), (233,false), (241,false), (225,false), (249,false), (257,false), (253,false), (217,true), (247,false), (239,false), (235,false), (251,false), (227,false), (242,false)]

theorem unit27809 : Excluded unit27809Guard :=
  exclude_tree _ (.leaf 19 114615293070981270528872678073649597857240749360903612707733134797631247089118055513651436283605109649015384223408815850737314807687160006486) (by decide +kernel)

#print axioms unit22536
#print axioms unit24770
#print axioms unit27359
#print axioms unit27809
end Green17FastPropagation.F6.Hinted.FrontierSixTerminalUnits
