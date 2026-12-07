module
public import SparseMaskValues

@[expose] public section
local notation "ℕ" => Nat
local notation "ℤ" => Int

namespace W844MiddleSlice4_1.RowCertificate
open W844Large4 Prepared Joined SegmentSplit
namespace Micro1_6
def primes0 : List Nat := [1889,1901,1907,1913,1931,1933]

def r1 := rough6 - removedBits 6 0x3c6878b0ef21dcc3b68761

def m1 := mask1_6

def primes1 : List Nat := [1949,1951,1973,1979,1987,1993]

def r2 := r1 - removedBits 6 0x3e487c30f761ed43cf879d

def m2 := m1

def primes2 : List Nat := [1997,1999,2003,2011,2017,2027]

def r3 := r2 - removedBits 6 0x3f587e10fb61f4c3e787cd

def m3 := m2

def primes3 : List Nat := [2029,2039,2053,2063,2069,2081]

def r4 := r3 - removedBits 6 0x4108815101e20143fb87ed

def m4 := m3

def primes4 : List Nat := [2083,2087,2089,2099,2111,2113]

def r5 := r4 - removedBits 6 0x420883f106620a44138823

def m5 := m4

def primes5 : List Nat := [2129,2131,2137,2141,2143,2153]

def r6 := r5 - removedBits 6 0x434885f10ba21644298851

def m6 := m5

def primes6 : List Nat := [2161,2179,2203,2207,2213,2221]

def r7 := r6 - removedBits 6 0x45688a5113e226c4418871

def m7 := m6

def primes7 : List Nat := [2237,2239,2243,2251,2267,2269]
end Micro1_6
end W844MiddleSlice4_1.RowCertificate
