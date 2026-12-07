import ResidualModelData

namespace Erdos132.TenMeasuredCarriers

open Erdos132.TenResidualExtensions (Carrier models)
open Erdos132.ResidualScreen (Geometry shard)
open Erdos132.ResidualCarrierIdentities
open Erdos132.ResidualFactors (polynomial)

structure Template where
  carrier : Carrier
  geometry : Geometry
  coverage : ExactModel
  modulus : List ℤ
  splitRoot : ℕ

structure Valid (b : Template) : Prop where
  indexed : b.carrier∈models
  primeNonzero : b.geometry.p≠0
  atMostFourteen : b.carrier.sites≤14
  monicData : b.coverage.relation=b.modulus++[1]
  irreducible : Irreducible ((polynomial b.modulus).map (algebraMap ℤ ℚ))
  split : atRoot (b.splitRoot:ZMod b.geometry.p) b.coverage.relation=0
  exactEquations : checked b.coverage b.carrier b.geometry=true
  numericData : dataCheck b.coverage b.carrier b.geometry (b.splitRoot:ZMod b.geometry.p)=true
  oldData : coreNames b.carrier b.geometry=true
  allFrames : (List.range 10).all (shard b.geometry b.carrier)=true

end Erdos132.TenMeasuredCarriers
