import Triple92

namespace Green17Upper.Quota92

theorem triple_of_walk (p q r : Nat)
    (checked : walk (program [(23,q),(46,r)]) 23 0 0 p=false) :
    triple p q r=false := checked

end Green17Upper.Quota92
