import Mathlib

namespace W163.KernelShadow

-- A four-set with no matching of allowed edges is exactly a four-set
-- containing a forbidden three-star or a forbidden triangle.
def badMatchings (ab ac ad bc bd cd : Bool) : Bool :=
  (ab || cd) && (ac || bd) && (ad || bc)

def hasStar (ab ac ad bc bd cd : Bool) : Bool :=
  (ab && ac && ad) || (ab && bc && bd) ||
  (ac && bc && cd) || (ad && bd && cd)

def hasTriangle (ab ac ad bc bd cd : Bool) : Bool :=
  (ab && ac && bc) || (ab && ad && bd) ||
  (ac && ad && cd) || (bc && bd && cd)

theorem fourSetCriterion (ab ac ad bc bd cd : Bool) :
    badMatchings ab ac ad bc bd cd =
      (hasStar ab ac ad bc bd cd || hasTriangle ab ac ad bc bd cd) := by
  cases ab <;> cases ac <;> cases ad <;> cases bc <;> cases bd <;> cases cd <;> decide

def positiveOutdegree (ab ac ba bc ca cb : Bool) : Bool :=
  (ab || ac) && (ba || bc) && (ca || cb)

def hasDirectedCycle (ab ac ba bc ca cb : Bool) : Bool :=
  (ab && bc && ca) || (ac && cb && ba)

def hasIncomingMutual (ab ac ba bc ca cb : Bool) : Bool :=
  (ab && ba && (ca || cb)) || (ac && ca && (ba || bc)) ||
  (bc && cb && (ab || ac))

theorem threeSetCriterion (ab ac ba bc ca cb : Bool) :
    positiveOutdegree ab ac ba bc ca cb =
      (hasDirectedCycle ab ac ba bc ca cb || hasIncomingMutual ab ac ba bc ca cb) := by
  cases ab <;> cases ac <;> cases ba <;> cases bc <;> cases ca <;> cases cb <;> decide

-- A triple with an outside vertex has an incident-edge pair with both
-- edges noninternal. This is the finite support separation used in prolongation.
def triOutsidePair (a b c : Bool) : Bool :=
  (!(a && b) && !(a && c)) ||
  (!(a && b) && !(b && c)) ||
  (!(a && c) && !(b && c))

theorem tripleSupport (a b c : Bool) :
    triOutsidePair a b c = !(a && b && c) := by
  cases a <;> cases b <;> cases c <;> decide

-- At least two outside vertices iff some perfect matching has both edges
-- noninternal. 'true' means the vertex belongs to the internal support.
def twoOutside (a b c d : Bool) : Bool :=
  (!a && !b) || (!a && !c) || (!a && !d) ||
  (!b && !c) || (!b && !d) || (!c && !d)

def quadOutsideMatching (a b c d : Bool) : Bool :=
  (!(a && b) && !(c && d)) ||
  (!(a && c) && !(b && d)) ||
  (!(a && d) && !(b && c))

theorem quadrupleSupport (a b c d : Bool) :
    quadOutsideMatching a b c d = twoOutside a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

#print axioms fourSetCriterion
#print axioms threeSetCriterion
#print axioms tripleSupport
#print axioms quadrupleSupport

end W163.KernelShadow
