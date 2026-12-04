"""Recompute each listed move from the initial position and verify the reported counts."""
import json
import sys
from pathlib import Path
from replay import Board


def check_file(p):
    data = json.loads(p.read_text())
    board = Board(*data["board"])
    state = board.start
    prefix = data["prefix_from_empty"]
    turns = data["turns"]
    for i, mask in enumerate(prefix + [r["mask"] for r in turns]):
        moves = board.moves(state)
        e = next((e for e in moves if board.mask(e[0]) == mask), None)
        if e is None or e[3]:
            raise ValueError(f"{p.name} has no surviving move at turn {i}")
        if i < len(prefix):
            assert len(e[0])==1 and not e[1]
        else:
            if i == len(prefix):
                assert state[2] and state[3] == 1
                assert board.mask(state[0]) == data["black_seed"] and board.mask(state[1]) == data["white_seed"]
            r = turns[i-len(prefix)]
            own,opp=(state[0],state[1]) if state[2] else (state[1],state[0])
            previous=len(own)+state[3]-1
            after=len(own)+len(e[0])
            expected={
                "black":state[2], "allowance":state[3], "mask":mask, "placed":len(e[0]),
                "max_card":len(moves[0][0]), "max_legal":len(moves[0][0]), "captures":len(e[1]),
                "capture_count":len(e[1]),"mover_after":after,"previous_mover":previous,
                "mover_previous_post_turn_count":previous, "opponent":len(opp),
                "opponent_post_turn_count":len(opp),"historical_max_before":max(previous,len(opp)),
                "historical_max_after":max(after,len(opp)),
            }
            for key,value in r.items():
                assert key in expected and value==expected[key],(i,key,value,expected.get(key))
        state=e[2]
    print(f"{p.name}: verified {len(prefix)+len(turns)} nonterminal moves")


if __name__=="__main__":
    for arg in sys.argv[1:]:
        check_file(Path(arg))
