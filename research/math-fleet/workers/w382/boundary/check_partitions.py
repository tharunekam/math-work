"""Check the population-22 specialization of the shared interval-partition theorem."""
from pathlib import Path
import runpy

runpy.run_path(str(Path(__file__).with_name("check_partition_tables.py")), run_name="__main__")
