"""Generate the Lean certificate for the 29-label example from census line 524."""
import itertools
import json
from pathlib import Path

root = Path(__file__).parent
data = json.loads((root / "critical-shadow-n11.json").read_text())[0]["first_nonfolding"]["29"]
edges = data["edges"]
triangles = [(i,k,j) for i,j,k in data["triangles"]]
adj = [set() for _ in edges]
for triangle in triangles:
    for u,v in itertools.permutations(triangle,2):
        adj[u].add(v)
# Each cell stores one witnessing face for the ordered pair, packed in five bits.
# A nonconflicting pair needs no face; its zero default is tested like every other entry.
face_index = [[0 for _ in edges] for _ in edges]
for i, triangle in enumerate(triangles):
    for x, y in itertools.permutations(triangle, 2):
        face_index[x][y] = i
face_index_rows = [sum(face << (5 * y) for y, face in enumerate(row)) for row in face_index]

def tree(assigned, indent=2):
    if len(assigned)==len(edges):
        raise ValueError("The witness has a proper colouring")
    x = max((i for i in range(len(edges)) if i not in assigned),
            key=lambda i:(len({assigned[j] for j in adj[i] if j in assigned}),len(adj[i]),-i))
    children = []
    for color in range(3):
        conflict = next((y for y in sorted(adj[x]) if assigned.get(y)==color), None)
        children.append(f"(.clash {x} {conflict})" if conflict is not None
                        else tree(assigned | {x:color}, indent + 2))
    if all(ch.startswith("(.clash") for ch in children):
        return f"(.split {x} {' '.join(children)})"
    gap = "\n" + " " * (indent + 2)
    return f"(.split {x}{gap}{gap.join(children)})"
def vector(items):
    return "#["+", ".join(items)+"]"
def pairs(items):
    return vector(["("+", ".join(map(str,t))+")" for t in items])
rows = [sum(1 << b for a,b in edges if a==i) + sum(1 << a for a,b in edges if b==i) for i in range(11)]
code=(root/"nonfold-witness.template").read_text().replace("HOST_MASKS",vector(map(str,rows))).replace("EDGE_ENDPOINTS",pairs(edges)).replace("FACES",pairs(triangles)).replace("FACE_INDEX_ROWS",vector(map(str, face_index_rows))).replace("SEARCH_TREE",tree({}))
(root / "NonfoldData.lean").write_text(code)
