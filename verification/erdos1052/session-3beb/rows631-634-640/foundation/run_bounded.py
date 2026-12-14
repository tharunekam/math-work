"""Run the pinned Lean or leanchecker with immutable logs and a shared lock."""

import argparse
from pathlib import Path
import sys

from bounded_lean import ROOT, SDK, run


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cwd', required=True, help='Working directory and Lean module root')
    parser.add_argument('--prefix', required=True, help='New absolute prefix for logs and receipt')
    parser.add_argument('--lean-path', default=str(ROOT), help='Colon-separated compiled module paths')
    parser.add_argument('--timeout', type=int, default=300)
    parser.add_argument('--rss-mib', type=int, default=3500)
    parser.add_argument('command', nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.command
    if command and command[0] == '--':
        command = command[1:]
    if not command:
        parser.error('Supply -- lean <arguments> or -- leanchecker <arguments>.')
    executable = Path(command[0])
    name = executable.name
    if name not in ('lean', 'leanchecker'):
        parser.error('Only the pinned Lean and leanchecker executables are allowed.')
    expected = (SDK / 'bin' / name).resolve()
    if command[0] != name and executable.resolve() != expected:
        parser.error('Executable must be the pinned SDK binary or its bare command name.')
    command[0] = str(expected)
    if name == 'lean':
        options = command[1:]
        for index, option in enumerate(options):
            if option in ('-j', '--threads', '-M', '--memory', '-D'):
                if index + 1 == len(options):
                    parser.error(f'Missing value after {option}.')
                value = options[index + 1]
                if option in ('-j', '--threads') and value != '1':
                    parser.error('Lean must use one thread.')
                if option in ('-M', '--memory') and value != str(args.rss_mib):
                    parser.error('Lean heap limit must equal the RSS limit.')
                if option == '-D' and value.startswith('warningAsError=') and value != 'warningAsError=true':
                    parser.error('Warnings must remain errors.')
            elif option.startswith('-j') and option != '-j1':
                parser.error('Lean must use one thread.')
            elif option.startswith('--threads=') and option != '--threads=1':
                parser.error('Lean must use one thread.')
            elif option.startswith('-M') and option != '-M' + str(args.rss_mib):
                parser.error('Lean heap limit must equal the RSS limit.')
            elif option.startswith('--memory=') and option != '--memory=' + str(args.rss_mib):
                parser.error('Lean heap limit must equal the RSS limit.')
            elif option.startswith('-DwarningAsError=') and option != '-DwarningAsError=true':
                parser.error('Warnings must remain errors.')
        command[1:1] = ['-j1', '-M' + str(args.rss_mib), '-DwarningAsError=true']
    try:
        result = run(command, args.cwd, args.prefix,
                     extra_env={'LEAN_PATH': args.lean_path},
                     timeout=args.timeout, rss_mib=args.rss_mib)
    except (FileExistsError, ValueError) as error:
        parser.error(str(error))
    if result['stopped_by'] == 'timeout':
        return 124
    if result['stopped_by'] == 'rss_ceiling':
        return 137
    return result['exit_code'] if result['exit_code'] >= 0 else 128 - result['exit_code']


if __name__ == '__main__':
    sys.exit(main())
