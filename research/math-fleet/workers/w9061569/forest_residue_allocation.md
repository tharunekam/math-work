# Exact forest residue allocation

This extends the paired-triangle parity result to partitions whose cross-class triangle-covered edge support is a forest. It is a finite class-triangle allocation criterion, not a characterization of graph realizability.

For any graph G with edge-disjoint triangles (in particular C4-free), let a_i count internal covered edges in class i, m_e count cross-class covered edges on support H. If H is a forest, no actual triangle has three distinct classes. Hence every m_e is even, and put w_e=m_e/2. Every two-class triangle of type iij uses one internal edge of class i and two cross edges of ij. Let x_{ei} be its allocation count at endpoint i. The exact integral class allocation conditions are x_{ei}+x_{ej}=w_e, x>=0 integers, and a_i=sum_{e incident i} x_{ei}+3u_i with u_i>=0 integer.

There is a residue-free-search characterization on forests. First, in each connected tree T (including singleton), sum_{i in T} a_i - sum_{e in T} w_e must be divisible by 3. For each edge e=ij delete it, and let S,T be the sides in its connected tree. The assignment residues are forced:
s_{ei} = (sum_{v in S} a_v - sum_{f internal S} w_f) mod 3,
s_{ej} = (sum_{v in T} a_v - sum_{f internal T} w_f) mod 3,
with residues in {0,1,2}. Indeed summing the vertex ledgers over one side gives a(S)=3u(S)+w(E(S))+x_{ei}. Both residues must fit, s_{ei}+s_{ej}<=w_e, and their sum is congruent to w_e by the component condition. The per-class mandatory use S_i=sum incident s_{ei} must be <=a_i. Moreover S_i congruent a_i mod3 follows from the component congruence: each incident edge's opposite side is one of the disjoint components after deleting i, so s_{ei} congruent w_e - a(opposite side)+w(E(opposite side)). Sum over incident edges; sum w_e plus opposite internal weights equals total tree weight, and sum a(opposite) equals total tree mass minus a_i.

Define residual packet demand W_e=(w_e-s_{ei}-s_{ej})/3 and packet capacity B_i=(a_i-S_i)/3. The exact final condition is ordinary Hall, for every subset U, sum_{e internal U} W_e <= sum_{i in U} B_i. Necessity follows from x_{ei}=s_{ei}+3p_{ei}. Sufficiency: route W_e units from each edge to either endpoint with capacities B_i by integral capacitated max flow; the subset conditions are necessary and sufficient, since any edge-demand subset is contained in the internal edge set of its incident vertices. Then x_{ei}=s_{ei}+3p_{ei}, and fill unused B_i packets with monochromatic triangles. This proves necessity and sufficiency of the four stages (component, edge, vertex, packet Hall) using one ordinary flow test and no search over residues.

## Three independent exact obstructions

All examples below are abstract quotients. They pass the ordinary fractional Hall tests and global divisibility, even individual vertex residue capacity for the first example. They are not claimed to satisfy all actual graph constraints.

1. Four-class path, w=(1,1,1), a=(0,3,0,3). Every individual residue is zero, total a=6, total w=3, total actual quotient edge count a+2w=12, divisible by three. Fractional (even ordinary integral capacity) allocation can assign edge weights to adjacent positive-capacity vertices. But the central edge has forced residues 2 at BOTH endpoints (each side has internal weight 1 and mass 3), exceeding demand 1.
2. Three-class path, w=(1,2), a=(3,0,3). Edge residues are (0,1) and (2,0); each edge fits, but middle class mandatory use is 3 despite capacity zero. Global congruences and ordinary Hall hold.
3. Four-class path, w=(1,3,2), a=(3,1,2,3). Edge residues (0,1),(0,0),(2,0) fit and mandatory class use (0,1,2,0) fits. Packet demands (0,1,0) and capacities (1,0,0,1) fail Hall on the middle two classes. This strictly separates the packet step from both preceding local residue stages.

## Audit and formal scope

Independent exact integer audit erdos552_forest_residue_audit.py SHA256 66c8a843689fcc1bcbbf55e15ac993be8e76d505f78eaef9480b61cc692d1394, JSON 81b642c159012f06f42c5f2832764702fa404ee48028f841e84bd99e3ad451d0. Both final executions byte-identical. Exhaustive 92,100 small weighted forest quotients matched direct enumeration of all endpoint splits, including 11,102 feasible and 80,998 infeasible. Against ordinary fractional Hall plus global congruences and global residue budget, strict separations: 2,013 edge, 836 vertex, 132 packet. Additionally 126 actual C4-free graph controls, 3,513 feasible forest partition ledgers (1,744 with nonempty cross support), all checked against direct enumeration. The first audit run had a duplicate diagnostic dictionary key, fixed before final runs. Local attachments only; no remote full audit bytes claimed.

Lean module regular/ForestResidueAllocation.lean formalizes the cut residue, edge and vertex packet ledgers, reconstruction, and three scalar separations. Full graph extraction, forest residue uniqueness and flow equivalence are mathematical, not end-to-end formalized. No canonical prize submission is warranted. 
