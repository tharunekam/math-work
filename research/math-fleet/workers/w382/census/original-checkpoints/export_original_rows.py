"""Export the exact original non-obstructed key tree, with its original corpus checks."""
import json
from pathlib import Path
from dense_prefix_forest import prefix_forest, lean_forest

def export_original_rows(key, words, front, small, caps, filename):
    population, width = 21, 45
    i, count, expected_nodes, _, obstruction = front[key]
    assert i == key and obstruction < 0 and len(words) == count
    state, tree, visited = prefix_forest(population, key, words, small, caps,
                                        budget=2400, terminal_cost=71)
    assert state[0] == 12 and state[1] == key and visited == expected_nodes
    rows = []
    predicate = "(continuation backScore Back.rows)"
    root = lean_forest(state, tree, predicate, f"{key:04}", rows)
    data = dict(key=key, rows=rows, root=root, state=state,
                expected_words=count, front_nodes=visited, width=width)
    Path(filename).write_text(json.dumps(data, separators=(",",":"))+"\n",
                              encoding="utf-8", newline="\n")
    return root
