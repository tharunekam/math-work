"""Repartition a complete trace at dependency-sensitive boundaries; every row remains kernel-checked."""

import argparse
from pathlib import Path

ENDS = {48:[304,394,551,693,888,1139,1276,1389,1475,1584,1652,1728,1780,1829,1897,1962,2068,2277,2406,2549,2791,3010,3149,3276,3387,3527,3667,3747,3845,4091,4211,4278,4438,4507,4569,4731,4808,4879,4934,5028,5094,5143,5213,5239,5290,5374,5435,5484],52:[304,393,543,682,809,909,1139,1276,1389,1475,1584,1652,1728,1780,1829,1897,1962,2068,2277,2406,2549,2791,2976,3083,3173,3336,3421,3541,3672,3747,3845,4083,4163,4265,4372,4466,4546,4697,4750,4817,4882,4934,5027,5083,5118,5189,5228,5276,5306,5379,5435,5484],56:[304,393,543,682,809,909,1104,1186,1284,1392,1475,1584,1652,1728,1780,1822,1887,1939,2034,2089,2277,2406,2549,2791,2976,3083,3173,3336,3421,3541,3672,3747,3845,4083,4163,4265,4335,4439,4506,4561,4701,4753,4817,4882,4934,4998,5056,5097,5135,5192,5228,5276,5306,5379,5435,5484],58:[304,393,543,682,809,909,1104,1186,1284,1392,1475,1584,1652,1728,1780,1822,1887,1939,2034,2089,2277,2393,2510,2580,2791,2972,3040,3154,3276,3383,3467,3559,3672,3747,3845,4083,4163,4265,4335,4439,4506,4561,4701,4753,4817,4882,4934,4998,5056,5097,5135,5192,5228,5276,5306,5379,5435,5484],64:[223,364,434,551,672,740,879,926,1104,1186,1284,1392,1475,1584,1651,1699,1770,1793,1839,1897,1940,2026,2071,2225,2298,2401,2510,2580,2791,2972,3040,3154,3276,3383,3467,3559,3663,3728,3784,3857,4076,4120,4226,4272,4366,4444,4509,4561,4701,4753,4817,4882,4934,4998,5056,5097,5135,5192,5228,5276,5306,5379,5435,5484],70:[223,364,434,551,672,740,879,926,1104,1186,1284,1389,1450,1546,1610,1652,1699,1770,1793,1839,1897,1940,2026,2071,2225,2298,2401,2510,2580,2763,2848,2940,3010,3088,3157,3276,3383,3467,3559,3663,3728,3784,3857,4076,4120,4226,4272,4366,4444,4509,4561,4692,4732,4786,4825,4879,4930,4966,5027,5065,5097,5135,5192,5228,5275,5304,5374,5414,5456,5484]}

def pieces(start, end):
    out=[]
    for k in range(start//48,(end-1)//48+1):
        lo=max(0,start-48*k)
        hi=min(48,end-48*k)
        value=f"stepBlock{k}"
        if lo: value=f"({value}.drop {lo})"
        if hi<48 and end!=5484: value=f"({value}.take {hi-lo})"
        out.append(value)
    return " ++ ".join(out)

def repartition(s, groups):
    opts="set_option maxRecDepth 131072 in\nset_option maxHeartbeats 0 in\n"
    first=s.index(opts+"private def archive1 : Archive")
    last=s.index(opts+"private theorem finalRow",first)
    if "25141" not in s[last:]:
        raise ValueError("Only complete 5484-row inputs are supported")
    fixed_stop="private def extendArchive (d : Array Nat) (a : Archive) (n : Nat)" in s
    eager="private inductive Trail " in s
    witness="by\n  apply Subtype.mk\n  conv => rhs; reduce"
    if eager:
        witness="by\n  apply Subtype.mk\n  repeat\n    apply Trail.step\n    · conv => rhs; reduce\n  exact Trail.nil"
    result=s[:first]
    start=0
    for j,end in enumerate(ENDS[groups],1):
        stop=f" {19658+end}" if fixed_stop else ""
        result+=opts+f"private def archive{j} : Archive :=\n"
        result+=f"  extendArchive parentDictionary archive{j-1}{stop} ({pieces(start,end)}) ({witness})\n"
        start=end
    import re
    tail=re.sub(r"archive[0-9]+\.(read|sound)",lambda m:f"archive{groups}.{m[1]}",s[last:])
    return result+tail

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("input",type=Path)
    p.add_argument("output",type=Path)
    p.add_argument("--groups",type=int,choices=ENDS,default=56)
    a=p.parse_args()
    out=repartition(a.input.read_text(),a.groups)
    a.output.write_text(out)
    print(len(out.encode()),a.output)
