"""Cross-check every six-point obstruction against the independently reconstructed model bits."""
from itertools import combinations
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
TRIPLES = {t:i for i,t in enumerate(combinations(range(16),3))}
LOCAL = list(combinations(range(6),3))
LOCAL_IDS = {t:i for i,t in enumerate(LOCAL)}


def project(bits, points):
    return sum(((bits >> TRIPLES[tuple(points[j] for j in triple)]) & 1) << i
               for i,triple in enumerate(LOCAL))


def run(sharpness):
    allowed = set(map(int, (HERE/"allowed.txt").read_text().split()))
    table = json.loads((HERE/"local-clauses.json").read_bytes())
    banned = set(table["summary"]["banned_joined_patterns"])
    templates = {}
    for n in [2,3]:
        for inside in combinations(range(1,5), n):
            false = (0,*inside,5)
            true = (0,*(x for x in range(1,5) if x not in inside),5)
            required = tuple(sorted([2*LOCAL_IDS[false[i:i+3]] for i in range(len(false)-2)] +
                                    [2*LOCAL_IDS[true[i:i+3]]+1 for i in range(len(true)-2)]))
            hit = [k for k in banned if all(((k>>(x//2)) & 1)==x%2 for x in required)]
            if len(hit)!=1:
                raise ValueError("expected unique oriented hexagon")
            templates[required] = {"pattern":hit[0],"false_chain":false,"true_chain":true,"certificate":required}
    if set(templates)!=set(map(tuple, table["cover"])) or {row["pattern"] for row in templates.values()}!=banned:
        raise ValueError("finite minimum cover is different from the ten chain partitions")
    deletion_checks=0
    for row in json.loads((sharpness/"vertex-deletions.json").read_bytes())["rows"]:
        bits=int(row["model_bits_lsb_variable_one"],16)
        for six in combinations([x for x in range(16) if x!=row["omitted_vertex"]],6):
            if project(bits,six) not in allowed:
                raise ValueError("an induced deletion coloring has a forbidden hexagon")
            deletion_checks+=1
    disjunct_checks=[]
    for row in json.loads((sharpness/"disjunct-models.json").read_bytes())["rows"]:
        bits=int(row["model_bits_lsb_variable_one"],16);counts={"4+4":0,"5+3":0}
        kinds={r["pattern"]:str(len(r["false_chain"]))+"+"+str(len(r["true_chain"])) for r in templates.values()}
        for six in combinations(range(16),6):
            k=project(bits,six)
            if k not in allowed:
                counts[kinds[k]]+=1
        if counts[row["excluded_conclusion"]]!=0 or sum(counts.values())==0:
            raise ValueError("six-point table and direct geometric model disagree")
        disjunct_checks.append({"excluded":row["excluded_conclusion"],"joined_six_subsets":counts})
    return sorted(templates.values(),key=lambda r:r["certificate"]), {"admissible_patterns":len(allowed),
           "banned_joined_patterns":len(banned),"fifteen_point_model_six_subsets_checked":deletion_checks,
           "full_model_counts":disjunct_checks}


if __name__=="__main__":
    templates,record=run(Path(sys.argv[1]))
    (HERE/"hexagons.json").write_text(json.dumps(templates,indent=2)+"\n")
    (HERE/"support-model-audit.json").write_text(json.dumps(record,indent=2)+"\n")
    print(record)
