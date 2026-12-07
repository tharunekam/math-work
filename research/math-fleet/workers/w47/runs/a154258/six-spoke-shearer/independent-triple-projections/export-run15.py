"""Emit the original run15 projection-table layout from independently verified JSON."""
import json
from pathlib import Path
import sys

for filename in sys.argv[1:]:
    record = json.loads(Path(filename).read_bytes())
    for row in record if isinstance(record, list) else [record]:
        a,b,c = row["support"]
        D = a*b*c
        assert row["D"]==D and row["exact_period"]==2*row["mode"]*D
        assert row["ordered_cells_per_phase"]==2*D*D
        values = [a,b,c,row["mode"],row["prime"]]
        assert len(row["phases"])==6
        for phase in row["phases"]:
            assert [x[0] for x in phase]==list(range(1,8))
            for _,left,right,combined in phase:
                assert 0<max(left,right)<=combined<=left+right
                values.extend((left,right,combined))
        assert len(values)==131
        print(*values)
