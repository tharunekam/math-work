"""Independently identify the nine-site survivors up to exact graph isomorphism."""
import json
from collections import Counter
from check_ten_dyadic_residues import enumerate_form, tables


def signatures(graph):
    deg = [sum(row) for row in graph]
    return [(deg[i], tuple(sorted(deg[j] for j,edge in enumerate(row) if edge)))
            for i,row in enumerate(graph)]


def isomorphic(first, second):
    left, right = signatures(first), signatures(second)
    if sorted(left) != sorted(right):
        return False
    freq = Counter(left)
    order = sorted(range(len(left)), key=lambda i:freq[left[i]])
    matched = {}
    used = set()
    def extend():
        if len(matched)==len(order):
            return True
        v=order[len(matched)]
        for j,color in enumerate(right):
            if j in used or left[v]!=color:
                continue
            if any(first[v][w]!=second[j][image] for w,image in matched.items()):
                continue
            matched[v]=j
            used.add(j)
            if extend():
                return True
            del matched[v]
            used.remove(j)
        return False
    return extend()


def main():
    families=[]
    for sign in (-1,1):
        matrix=tables(sign)
        for sites in enumerate_form(sign,9)["counterexamples"]:
            graph=[[matrix[i][j] for j in sites] for i in sites]
            for entry in families:
                if isomorphic(graph,entry["graph"]):
                    entry["population"]+=1
                    break
            else:
                families.append({"population":1,"graph":graph,"sign":sign,
                                 "coordinates_as_ternary_codes":sites})
    for item in families:
        graph=item.pop("graph")
        item["marked_neighbours"]=[[j for j,edge in enumerate(row) if edge] for row in graph]
    assert [x["population"] for x in families]==[72,240,192,96,24]
    print(json.dumps(families,indent=2))


if __name__ == "__main__":
    main()
