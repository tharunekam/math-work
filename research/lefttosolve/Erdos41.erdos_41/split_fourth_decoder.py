"""Split the finite inverse certificate by leading indices for low-memory kernel checking."""
import argparse
from pathlib import Path


def combine(proof, name, expression, terms, labels):
    proof.extend([f"theorem {name} : {expression}=true := by",
                  "  change ("+" && (".join(terms+["true"])+")"*len(terms)+")=true",
                  "  rw ["+",".join(labels)+"]","  rfl"])


def split(folder,last):
    name=f"ThreeHalvesFourthWindow{last}"
    row=[3**i//2**i for i in range(21,last+1)]
    prefix=["module","prelude","public import "+name+"Data","","@[expose] public section",
            "namespace Erdos41."+name,"open WordDecoder",""]
    labels=[]
    modules=[]
    for i,a in enumerate(row):
        proof=prefix.copy()
        second_labels=[]
        for j in range(i,len(row)):
            b=row[j]
            terms=[]
            third_labels=[]
            for k in range(j,len(row)):
                c=row[k]
                t=f"checks row decode 1 {c} {a+b+c} [{c},{b},{a}]"
                label=f"third_{i}_{j}_{k}"
                terms.append(t)
                third_labels.append(label)
                proof.extend(["set_option maxRecDepth 40000 in","set_option maxHeartbeats 0 in",
                              f"theorem {label} : {t}=true := rfl"])
            name2=f"second_{i}_{j}"
            second_labels.append(name2)
            combine(proof,name2,f"checks row decode 2 {b} {a+b} [{b},{a}]",terms,third_labels)
        label=f"first_{i}"
        labels.append(label)
        terms=[f"checks row decode 2 {row[j]} {a+row[j]} [{row[j]},{a}]" for j in range(i,len(row))]
        combine(proof,label,f"checks row decode 3 {a} {a} [{a}]",terms,second_labels)
        proof+=["end Erdos41."+name,"#print axioms Erdos41."+name+"."+label]
        module=name+f"First{i:02d}"
        modules.append(module)
        (folder/(module+".lean")).write_text("\n".join(proof)+"\n")
    final=["module","prelude"]+["public import "+s for s in modules]+["","@[expose] public section",
            "namespace Erdos41."+name,"open WordDecoder"]
    terms=[f"checks row decode 3 {a} {a} [{a}]" for a in row]
    combine(final,"all_words","checks row decode 4 0 0 []",terms,labels)
    final+=["theorem finite_b4 : RationalPowerOrder.BH 4 (fun x => x∈row) :=",
            "  certified row decode 4 all_words","end Erdos41."+name,
            "#print axioms Erdos41."+name+".finite_b4"]
    (folder/(name+".lean")).write_text("\n".join(final)+"\n")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder",type=Path)
    parser.add_argument("last",type=int)
    args=parser.parse_args()
    split(args.folder,args.last)
