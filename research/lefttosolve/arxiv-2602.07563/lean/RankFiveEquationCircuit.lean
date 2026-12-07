import RankFiveBoxArithmetic

namespace WastlundRankFiveCircuit

/- Each scalar is named once so that the same twenty recurrence equations can
be evaluated over integers, complex numbers, or univariate polynomials. -/
set_option linter.unusedVariables false

def node_h1 {R : Type*} [CommRing R] (m n z : R) : R :=
  (n-4)

def node_h2 {R : Type*} [CommRing R] (m n z : R) : R :=
  (n-3)

def node_h3 {R : Type*} [CommRing R] (m n z : R) : R :=
  (n-2)

def node_h4 {R : Type*} [CommRing R] (m n z : R) : R :=
  (n-1)

def node_h5 {R : Type*} [CommRing R] (m n z : R) : R :=
  (n-0)

def node_d10 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((m-0)*(node_h1 m n z))-(1*z))

def node_d11 {R : Type*} [CommRing R] (m n z : R) : R :=
  (node_h1 m n z)

def node_d20 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((m-0)*(node_h2 m n z))-(2*z))

def node_d21 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((m-1)*(node_h2 m n z))-(1*z))

def node_d22 {R : Type*} [CommRing R] (m n z : R) : R :=
  (node_h2 m n z)

def node_d30 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((m-0)*(node_h3 m n z))-(3*z))

def node_d31 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((m-1)*(node_h3 m n z))-(2*z))

def node_d32 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((m-2)*(node_h3 m n z))-(1*z))

def node_d33 {R : Type*} [CommRing R] (m n z : R) : R :=
  (node_h3 m n z)

def node_d40 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((m-0)*(node_h4 m n z))-(4*z))

def node_d41 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((m-1)*(node_h4 m n z))-(3*z))

def node_d42 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((m-2)*(node_h4 m n z))-(2*z))

def node_d43 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((m-3)*(node_h4 m n z))-(1*z))

def node_d44 {R : Type*} [CommRing R] (m n z : R) : R :=
  (node_h4 m n z)

def node_d50 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((m-0)*(node_h5 m n z))-(5*z))

def node_d51 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((m-1)*(node_h5 m n z))-(4*z))

def node_d52 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((m-2)*(node_h5 m n z))-(3*z))

def node_d53 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((m-3)*(node_h5 m n z))-(2*z))

def node_d54 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((m-4)*(node_h5 m n z))-(1*z))

def node_d55 {R : Type*} [CommRing R] (m n z : R) : R :=
  (node_h5 m n z)

def node_n00 {R : Type*} [CommRing R] (m n z : R) : R :=
  1

def node_n10 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((node_h1 m n z)*1)*(node_n00 m n z))

def node_n11 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((z*1)*(node_n10 m n z))+(((node_h1 m n z)*(node_d10 m n z))*(node_n00 m n z)))

def node_n20 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((node_h2 m n z)*(node_d11 m n z))*(node_n10 m n z))

def node_n21 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((((node_h2 m n z)*(node_d20 m n z))*(node_n11 m n z))+((((2*(m-1))*z)*1)*(node_n20 m n z)))+((((m-1)*(node_h2 m n z))*((node_d11 m n z)*(node_d20 m n z)))*(node_n10 m n z)))

def node_n22 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((z*1)*(node_n21 m n z))+(((node_h2 m n z)*((node_d20 m n z)*(node_d21 m n z)))*(node_n11 m n z)))

def node_n30 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((node_h3 m n z)*((node_d21 m n z)*(node_d22 m n z)))*(node_n20 m n z))

def node_n31 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((((node_h3 m n z)*((node_d22 m n z)*(node_d30 m n z)))*(node_n21 m n z))+((((3*(m-1))*z)*1)*(node_n30 m n z)))+((((m-1)*(node_h3 m n z))*(((node_d21 m n z)*(node_d22 m n z))*(node_d30 m n z)))*(node_n20 m n z)))

def node_n32 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((((node_h3 m n z)*((node_d30 m n z)*(node_d31 m n z)))*(node_n22 m n z))+((((2*(m-2))*z)*1)*(node_n31 m n z)))+((((m-2)*(node_h3 m n z))*(((node_d22 m n z)*(node_d30 m n z))*(node_d31 m n z)))*(node_n21 m n z)))

def node_n33 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((z*1)*(node_n32 m n z))+(((node_h3 m n z)*(((node_d30 m n z)*(node_d31 m n z))*(node_d32 m n z)))*(node_n22 m n z)))

def node_n40 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((node_h4 m n z)*(((node_d31 m n z)*(node_d32 m n z))*(node_d33 m n z)))*(node_n30 m n z))

def node_n41 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((((node_h4 m n z)*(((node_d32 m n z)*(node_d33 m n z))*(node_d40 m n z)))*(node_n31 m n z))+((((4*(m-1))*z)*1)*(node_n40 m n z)))+((((m-1)*(node_h4 m n z))*((((node_d31 m n z)*(node_d32 m n z))*(node_d33 m n z))*(node_d40 m n z)))*(node_n30 m n z)))

def node_n42 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((((node_h4 m n z)*(((node_d33 m n z)*(node_d40 m n z))*(node_d41 m n z)))*(node_n32 m n z))+((((3*(m-2))*z)*1)*(node_n41 m n z)))+((((m-2)*(node_h4 m n z))*((((node_d32 m n z)*(node_d33 m n z))*(node_d40 m n z))*(node_d41 m n z)))*(node_n31 m n z)))

def node_n43 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((((node_h4 m n z)*(((node_d40 m n z)*(node_d41 m n z))*(node_d42 m n z)))*(node_n33 m n z))+((((2*(m-3))*z)*1)*(node_n42 m n z)))+((((m-3)*(node_h4 m n z))*((((node_d33 m n z)*(node_d40 m n z))*(node_d41 m n z))*(node_d42 m n z)))*(node_n32 m n z)))

def node_n44 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((z*1)*(node_n43 m n z))+(((node_h4 m n z)*((((node_d40 m n z)*(node_d41 m n z))*(node_d42 m n z))*(node_d43 m n z)))*(node_n33 m n z)))

def node_n50 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((node_h5 m n z)*((((node_d41 m n z)*(node_d42 m n z))*(node_d43 m n z))*(node_d44 m n z)))*(node_n40 m n z))

def node_n51 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((((node_h5 m n z)*((((node_d42 m n z)*(node_d43 m n z))*(node_d44 m n z))*(node_d50 m n z)))*(node_n41 m n z))+((((5*(m-1))*z)*1)*(node_n50 m n z)))+((((m-1)*(node_h5 m n z))*(((((node_d41 m n z)*(node_d42 m n z))*(node_d43 m n z))*(node_d44 m n z))*(node_d50 m n z)))*(node_n40 m n z)))

def node_n52 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((((node_h5 m n z)*((((node_d43 m n z)*(node_d44 m n z))*(node_d50 m n z))*(node_d51 m n z)))*(node_n42 m n z))+((((4*(m-2))*z)*1)*(node_n51 m n z)))+((((m-2)*(node_h5 m n z))*(((((node_d42 m n z)*(node_d43 m n z))*(node_d44 m n z))*(node_d50 m n z))*(node_d51 m n z)))*(node_n41 m n z)))

def node_n53 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((((node_h5 m n z)*((((node_d44 m n z)*(node_d50 m n z))*(node_d51 m n z))*(node_d52 m n z)))*(node_n43 m n z))+((((3*(m-3))*z)*1)*(node_n52 m n z)))+((((m-3)*(node_h5 m n z))*(((((node_d43 m n z)*(node_d44 m n z))*(node_d50 m n z))*(node_d51 m n z))*(node_d52 m n z)))*(node_n42 m n z)))

def node_n54 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((((node_h5 m n z)*((((node_d50 m n z)*(node_d51 m n z))*(node_d52 m n z))*(node_d53 m n z)))*(node_n44 m n z))+((((2*(m-4))*z)*1)*(node_n53 m n z)))+((((m-4)*(node_h5 m n z))*(((((node_d44 m n z)*(node_d50 m n z))*(node_d51 m n z))*(node_d52 m n z))*(node_d53 m n z)))*(node_n43 m n z)))

def node_n55 {R : Type*} [CommRing R] (m n z : R) : R :=
  (((z*1)*(node_n54 m n z))+(((node_h5 m n z)*(((((node_d50 m n z)*(node_d51 m n z))*(node_d52 m n z))*(node_d53 m n z))*(node_d54 m n z)))*(node_n44 m n z)))

theorem map_node_h1 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_h1 m n z) = node_h1 (f m) (f n) (f z) := by
  simp only [node_h1, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one]

theorem map_node_h2 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_h2 m n z) = node_h2 (f m) (f n) (f z) := by
  simp only [node_h2, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one]

theorem map_node_h3 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_h3 m n z) = node_h3 (f m) (f n) (f z) := by
  simp only [node_h3, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one]

theorem map_node_h4 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_h4 m n z) = node_h4 (f m) (f n) (f z) := by
  simp only [node_h4, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one]

theorem map_node_h5 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_h5 m n z) = node_h5 (f m) (f n) (f z) := by
  simp only [node_h5, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one]

theorem map_node_d10 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_d10 m n z) = node_d10 (f m) (f n) (f z) := by
  simp only [node_d10, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_h1]

theorem map_node_d11 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_d11 m n z) = node_d11 (f m) (f n) (f z) := by
  simp only [node_d11, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_h1]

theorem map_node_d20 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_d20 m n z) = node_d20 (f m) (f n) (f z) := by
  simp only [node_d20, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_h2]

theorem map_node_d21 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_d21 m n z) = node_d21 (f m) (f n) (f z) := by
  simp only [node_d21, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_h2]

theorem map_node_d22 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_d22 m n z) = node_d22 (f m) (f n) (f z) := by
  simp only [node_d22, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_h2]

theorem map_node_d30 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_d30 m n z) = node_d30 (f m) (f n) (f z) := by
  simp only [node_d30, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_h3]

theorem map_node_d31 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_d31 m n z) = node_d31 (f m) (f n) (f z) := by
  simp only [node_d31, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_h3]

theorem map_node_d32 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_d32 m n z) = node_d32 (f m) (f n) (f z) := by
  simp only [node_d32, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_h3]

theorem map_node_d33 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_d33 m n z) = node_d33 (f m) (f n) (f z) := by
  simp only [node_d33, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_h3]

theorem map_node_d40 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_d40 m n z) = node_d40 (f m) (f n) (f z) := by
  simp only [node_d40, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_h4]

theorem map_node_d41 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_d41 m n z) = node_d41 (f m) (f n) (f z) := by
  simp only [node_d41, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_h4]

theorem map_node_d42 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_d42 m n z) = node_d42 (f m) (f n) (f z) := by
  simp only [node_d42, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_h4]

theorem map_node_d43 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_d43 m n z) = node_d43 (f m) (f n) (f z) := by
  simp only [node_d43, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_h4]

theorem map_node_d44 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_d44 m n z) = node_d44 (f m) (f n) (f z) := by
  simp only [node_d44, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_h4]

theorem map_node_d50 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_d50 m n z) = node_d50 (f m) (f n) (f z) := by
  simp only [node_d50, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_h5]

theorem map_node_d51 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_d51 m n z) = node_d51 (f m) (f n) (f z) := by
  simp only [node_d51, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_h5]

theorem map_node_d52 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_d52 m n z) = node_d52 (f m) (f n) (f z) := by
  simp only [node_d52, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_h5]

theorem map_node_d53 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_d53 m n z) = node_d53 (f m) (f n) (f z) := by
  simp only [node_d53, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_h5]

theorem map_node_d54 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_d54 m n z) = node_d54 (f m) (f n) (f z) := by
  simp only [node_d54, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_h5]

theorem map_node_d55 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_d55 m n z) = node_d55 (f m) (f n) (f z) := by
  simp only [node_d55, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_h5]

theorem map_node_n00 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_n00 m n z) = node_n00 (f m) (f n) (f z) := by
  simp only [node_n00, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one]

theorem map_node_n10 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_n10 m n z) = node_n10 (f m) (f n) (f z) := by
  simp only [node_n10, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_h1, map_node_n00]

theorem map_node_n11 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_n11 m n z) = node_n11 (f m) (f n) (f z) := by
  simp only [node_n11, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_n10, map_node_h1, map_node_d10, map_node_n00]

theorem map_node_n20 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_n20 m n z) = node_n20 (f m) (f n) (f z) := by
  simp only [node_n20, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_h2, map_node_d11, map_node_n10]

theorem map_node_n21 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_n21 m n z) = node_n21 (f m) (f n) (f z) := by
  simp only [node_n21, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_h2, map_node_d20, map_node_n11, map_node_n20, map_node_d11, map_node_n10]

theorem map_node_n22 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_n22 m n z) = node_n22 (f m) (f n) (f z) := by
  simp only [node_n22, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_n21, map_node_h2, map_node_d20, map_node_d21, map_node_n11]

theorem map_node_n30 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_n30 m n z) = node_n30 (f m) (f n) (f z) := by
  simp only [node_n30, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_h3, map_node_d21, map_node_d22, map_node_n20]

theorem map_node_n31 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_n31 m n z) = node_n31 (f m) (f n) (f z) := by
  simp only [node_n31, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_h3, map_node_d22, map_node_d30, map_node_n21, map_node_n30, map_node_d21, map_node_n20]

theorem map_node_n32 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_n32 m n z) = node_n32 (f m) (f n) (f z) := by
  simp only [node_n32, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_h3, map_node_d30, map_node_d31, map_node_n22, map_node_n31, map_node_d22, map_node_n21]

theorem map_node_n33 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_n33 m n z) = node_n33 (f m) (f n) (f z) := by
  simp only [node_n33, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_n32, map_node_h3, map_node_d30, map_node_d31, map_node_d32, map_node_n22]

theorem map_node_n40 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_n40 m n z) = node_n40 (f m) (f n) (f z) := by
  simp only [node_n40, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_h4, map_node_d31, map_node_d32, map_node_d33, map_node_n30]

theorem map_node_n41 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_n41 m n z) = node_n41 (f m) (f n) (f z) := by
  simp only [node_n41, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_h4, map_node_d32, map_node_d33, map_node_d40, map_node_n31, map_node_n40, map_node_d31, map_node_n30]

theorem map_node_n42 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_n42 m n z) = node_n42 (f m) (f n) (f z) := by
  simp only [node_n42, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_h4, map_node_d33, map_node_d40, map_node_d41, map_node_n32, map_node_n41, map_node_d32, map_node_n31]

theorem map_node_n43 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_n43 m n z) = node_n43 (f m) (f n) (f z) := by
  simp only [node_n43, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_h4, map_node_d40, map_node_d41, map_node_d42, map_node_n33, map_node_n42, map_node_d33, map_node_n32]

theorem map_node_n44 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_n44 m n z) = node_n44 (f m) (f n) (f z) := by
  simp only [node_n44, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_n43, map_node_h4, map_node_d40, map_node_d41, map_node_d42, map_node_d43, map_node_n33]

theorem map_node_n50 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_n50 m n z) = node_n50 (f m) (f n) (f z) := by
  simp only [node_n50, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_h5, map_node_d41, map_node_d42, map_node_d43, map_node_d44, map_node_n40]

theorem map_node_n51 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_n51 m n z) = node_n51 (f m) (f n) (f z) := by
  simp only [node_n51, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_h5, map_node_d42, map_node_d43, map_node_d44, map_node_d50, map_node_n41, map_node_n50, map_node_d41, map_node_n40]

theorem map_node_n52 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_n52 m n z) = node_n52 (f m) (f n) (f z) := by
  simp only [node_n52, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_h5, map_node_d43, map_node_d44, map_node_d50, map_node_d51, map_node_n42, map_node_n51, map_node_d42, map_node_n41]

theorem map_node_n53 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_n53 m n z) = node_n53 (f m) (f n) (f z) := by
  simp only [node_n53, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_h5, map_node_d44, map_node_d50, map_node_d51, map_node_d52, map_node_n43, map_node_n52, map_node_d43, map_node_n42]

theorem map_node_n54 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_n54 m n z) = node_n54 (f m) (f n) (f z) := by
  simp only [node_n54, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_h5, map_node_d50, map_node_d51, map_node_d52, map_node_d53, map_node_n44, map_node_n53, map_node_d44, map_node_n43]

theorem map_node_n55 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (m n z : R) :
    f (node_n55 m n z) = node_n55 (f m) (f n) (f z) := by
  simp only [node_n55, map_add, map_sub, map_mul, map_ofNat, map_zero, map_one, map_node_n54, map_node_h5, map_node_d50, map_node_d51, map_node_d52, map_node_d53, map_node_d54, map_node_n44]

end WastlundRankFiveCircuit
