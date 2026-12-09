import Index25Rows

namespace WilsonIndex25Certificate
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def verified0 : group0.all testRow=true := by decide +kernel

#print axioms verified0

def verified1 : group1.all testRow=true := by decide +kernel

#print axioms verified1

def verified2 : group2.all testRow=true := by decide +kernel

#print axioms verified2

def verified3 : group3.all testRow=true := by decide +kernel

#print axioms verified3

def verified4 : group4.all testRow=true := by decide +kernel

#print axioms verified4

def verified5 : group5.all testRow=true := by decide +kernel

#print axioms verified5

def verified6 : group6.all testRow=true := by decide +kernel

#print axioms verified6

def verified7 : group7.all testRow=true := by decide +kernel

#print axioms verified7

def verified8 : group8.all testRow=true := by decide +kernel

#print axioms verified8

def verified9 : group9.all testRow=true := by decide +kernel

#print axioms verified9

def verified10 : group10.all testRow=true := by decide +kernel

#print axioms verified10

def verified11 : group11.all testRow=true := by decide +kernel

#print axioms verified11

def verified12 : group12.all testRow=true := by decide +kernel

#print axioms verified12

def verified13 : group13.all testRow=true := by decide +kernel

#print axioms verified13

def verified14 : group14.all testRow=true := by decide +kernel

#print axioms verified14

def verified15 : group15.all testRow=true := by decide +kernel

#print axioms verified15

def verified16 : group16.all testRow=true := by decide +kernel

#print axioms verified16

def verified17 : group17.all testRow=true := by decide +kernel

#print axioms verified17

def verified18 : group18.all testRow=true := by decide +kernel

#print axioms verified18

def verified19 : group19.all testRow=true := by decide +kernel

#print axioms verified19

def verified20 : group20.all testRow=true := by decide +kernel

#print axioms verified20

def verified21 : group21.all testRow=true := by decide +kernel

#print axioms verified21

def verified22 : group22.all testRow=true := by decide +kernel

#print axioms verified22

def verified23 : group23.all testRow=true := by decide +kernel

#print axioms verified23

def verified24 : group24.all testRow=true := by decide +kernel

#print axioms verified24

def verified25 : group25.all testRow=true := by decide +kernel

#print axioms verified25

def verified26 : group26.all testRow=true := by decide +kernel

#print axioms verified26

theorem all_verified : allRows.all testRow=true := by
  simpa only [allRows,List.all_append,Bool.and_eq_true_iff,and_assoc] using And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (And.intro (verified0) verified1) verified2) verified3) verified4) verified5) verified6) verified7) verified8) verified9) verified10) verified11) verified12) verified13) verified14) verified15) verified16) verified17) verified18) verified19) verified20) verified21) verified22) verified23) verified24) verified25) verified26

#print axioms all_verified
end WilsonIndex25Certificate
