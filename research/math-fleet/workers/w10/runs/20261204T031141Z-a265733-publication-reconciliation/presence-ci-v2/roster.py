"""Run canonical eligible-batch discovery, retaining each underlying public search response."""
from datetime import datetime, timezone
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shlex
import shutil
import subprocess
import sys
import tempfile

REPO = "lefttosolve2/open-math-agents"
REMOTE = "https://github.com/" + REPO + ".git"
PINNED_LIB = "0264420b064a7ab2dffad3313f31ce2fcea9e065"
HEX = re.compile(r"[0-9a-f]{40}")
UTC = timezone.utc


def stamp():
    return datetime.now(UTC).isoformat()


def dump(path, value):
    path.write_text(json.dumps(value, sort_keys=True, indent=2) + "\n")


def public_env():
    env = {k: os.environ[k] for k in ("PATH", "HOME", "TMPDIR", "RUNNER_TEMP", "SSL_CERT_FILE",
                                       "SSL_CERT_DIR", "CURL_CA_BUNDLE") if k in os.environ}
    env.update(LC_ALL="C.UTF-8", GIT_TERMINAL_PROMPT="0", GIT_CONFIG_NOSYSTEM="1",
               GIT_CONFIG_GLOBAL=os.devnull, GIT_ASKPASS="/bin/false", GCM_INTERACTIVE="never")
    return env


def capture_gh(argv):
    """Called by list_open_batches. The single GET is saved before the original jq filter is applied."""
    folder = Path(os.environ["ROSTER_CAPTURE_DIR"])
    latch = Path(os.environ["ROSTER_SEARCH_LATCH"])
    if latch.exists():
        print("Previous search failed or is unfinished; no new request was sent", file=sys.stderr)
        return 1
    number = len(list(folder.glob("*.meta.json"))) + 1
    key = f"page-{number:03}"
    entry = {"started_utc": stamp()}
    try:
        with latch.open("x") as f:
            f.write(json.dumps({"started_utc": entry["started_utc"], "page": key}))
        if argv[:4] != ["api", "-X", "GET", "search/issues"] or len(argv) < 8 or argv[-2] != "--jq":
            raise ValueError("Only the canonical search/issues GET is permitted")
        fields = {}
        for i in range(4, len(argv)-2, 2):
            if argv[i] != "-f":
                raise ValueError("Unexpected GitHub search flag")
            name, value = argv[i+1].split("=", 1)
            if name in fields:
                raise ValueError("Repeated GitHub search field")
            fields[name] = value
        if (set(fields) != {"q","sort","order","per_page","page"} or fields["per_page"] != "100"
                or fields["page"] != "1" or fields["order"] != "asc"
                or fields["sort"] not in ("created","updated")
                or not fields["q"].startswith(f'repo:{REPO} is:pr is:open base:main in:title "[batch]"')):
            raise ValueError("Unexpected search scope")
        entry["fields"] = fields
        gh_env = public_env()
        gh_env.update(GH_TOKEN=os.environ["GH_TOKEN"], GH_HOST="github.com", GH_PROMPT_DISABLED="1",
                      GH_NO_UPDATE_NOTIFIER="1")
        gh = subprocess.run([os.environ["ROSTER_REAL_GH"], *argv[:-2]], env=gh_env,
                            capture_output=True, timeout=47, check=False)
        raw = gh.stdout
        (folder / (key+".json.gz")).write_bytes(gzip.compress(raw, compresslevel=4, mtime=0))
        entry.update(exit_code=gh.returncode, raw_sha256=hashlib.sha256(raw).hexdigest(), bytes=len(raw))
        if gh.returncode:
            code = re.search(rb"HTTP\s+(\d{3})", gh.stderr)
            entry["http_code"] = int(code[1]) if code else None
            raise ValueError("Public GitHub search GET failed; see recorded HTTP/exit status")
        response = json.loads(raw)
        if response.get("incomplete_results") is not False or not isinstance(response.get("items"), list):
            raise ValueError("GitHub reported incomplete search or missing items")
        total, items = response.get("total_count"), response["items"]
        if type(total) is not int or total < 0 or len(items) != min(100, total):
            raise ValueError("GitHub search page size disagrees with its count")
        numbers = [item.get("number") if isinstance(item, dict) else None for item in items]
        if any(type(n) is not int or n < 1 for n in numbers) or len(set(numbers)) != len(numbers):
            raise ValueError("A search page contains a duplicated or invalid PR number")
        entry["total_count"] = total
        entry["items"] = len(items)
        j = subprocess.run([os.environ["ROSTER_JQ"], "-r", argv[-1]], input=raw,
                           env=public_env(), capture_output=True, timeout=6, check=False)
        if j.returncode:
            raise ValueError("Local evaluation of the canonical jq expression failed")
        sys.stdout.buffer.write(j.stdout)
        sys.stdout.buffer.flush()
        entry["ok"] = True
    except (OSError, ValueError, KeyError, IndexError, subprocess.SubprocessError) as exc:
        # Do not emit raw response contents, HTTP headers, or authentication environment.
        entry["error"] = str(exc)
        print(f"Roster census stopped: {exc}", file=sys.stderr)
        return 1
    finally:
        entry["finished_utc"] = stamp()
        dump(folder / (key+".meta.json"), entry)
        if entry.get("ok"):
            latch.unlink()
    return 0


def sample(directory: Path, token: str):
    """Return all eligible PR numbers mapped to head, author, created_at, plus observed canonical main.

    A successful, validated ref listing may omit a PR head. Keep that PR in the
    roster with head=None. An incomplete inventory, failed Git or HTTP request,
    malformed reply, or missing canonical main raises with retained evidence.
    Use sibling directories for successive samples so a failed search remains latched job-wide.
    """
    directory = Path(directory).resolve()
    directory.mkdir(parents=True, exist_ok=True)
    rawdir = directory / "search-pages"
    rawdir.mkdir()
    report = {"status": "incomplete", "started_utc": stamp(), "repo": REPO,
              "canonical_batch_lib": PINNED_LIB}
    report_path = directory / "roster-summary.json"
    dump(report_path, report)
    base = Path(__file__).resolve().parent
    lib = base / "batch_lib.sh"
    try:
        code = lib.read_bytes()
        if hashlib.sha1(f"blob {len(code)}\0".encode()+code).hexdigest() != PINNED_LIB:
            raise ValueError("Pinned canonical batch_lib.sh identity mismatch")
        if not token:
            raise ValueError("Ordinary read token is unavailable")
        gh = shutil.which("gh")
        jq = shutil.which("jq")
        if not gh or not jq:
            raise ValueError("Missing GitHub CLI or jq")
        queue = directory / "eligible-queue.tsv"
        latch = directory.parent / "roster-search.blocked"
        if latch.exists():
            raise ValueError("Prior failed/unfinished search; no new network work")
        with tempfile.TemporaryDirectory() as td:
            shim = Path(td) / "gh"
            shim.write_text("#!/bin/sh\nexec "+shlex.quote(sys.executable)+" "+shlex.quote(str(Path(__file__).resolve()))+" --capture \"$@\"\n")
            shim.chmod(0o700)
            search = public_env()
            search.update(GH_TOKEN=token, ROSTER_CAPTURE_DIR=str(rawdir), ROSTER_SEARCH_LATCH=str(latch),
                          ROSTER_REAL_GH=gh, ROSTER_JQ=jq, BATCH_LIST_SECONDS="720",
                          BATCH_LIST_RETRY_SLEEP="0", BATCH_LIST_GAP="2", GH_PROMPT_DISABLED="1")
            search["PATH"] = td + os.pathsep + search["PATH"]
            with (directory / "list.log").open("wb") as log:
                result = subprocess.run(["timeout","--kill-after=5","760","bash","-uo","pipefail","-c",
                                         'source "$1" || exit 1; REPO=$2; list_open_batches "$3"',
                                         "discover",str(lib),REPO,str(queue)], env=search,
                                        stdout=log, stderr=subprocess.STDOUT, check=False)
            if result.returncode or latch.exists():
                raise ValueError("Canonical eligible-batch inventory incomplete; see captured pages/list.log")
        roster = {}
        for line in queue.read_text().splitlines():
            fields = line.split()
            if len(fields) != 3:
                raise ValueError("Invalid eligible queue row")
            num, author, created = fields
            if not re.fullmatch(r"[1-9][0-9]*",num) or num in roster:
                raise ValueError("Duplicate or invalid PR number")
            datetime.fromisoformat(created)
            roster[num] = {"head": None, "author": author, "created_at": created}
        if not roster:
            raise ValueError("No eligible batch heads were enumerated")
        report.update(search_finished_utc=stamp(), eligible_prs=len(roster),
                      search_pages=len(list(rawdir.glob("*.meta.json"))),
                      queue_sha256=hashlib.sha256(queue.read_bytes()).hexdigest())
        dump(report_path, report)
        keys = sorted(roster, key=int)
        main = None
        misses = []
        for first in range(0,len(keys),400):
            group = keys[first:first+400]
            refs = {f"refs/pull/{n}/head": n for n in group}
            if first+len(group) == len(keys):
                refs["refs/heads/main"] = None
            path = directory / f"ls-remote-{first//400+1:03}.tsv"
            observation = {"started_utc":stamp(),"requested_refs":list(refs)}
            try:
                with tempfile.TemporaryDirectory() as empty:
                    # Configuration applies only to this credential-free, isolated Git subprocess.
                    git_env = public_env()
                    git_env.update(HOME=empty, XDG_CONFIG_HOME=empty, GIT_CONFIG_COUNT="2",
                                   GIT_CONFIG_KEY_0="credential.helper", GIT_CONFIG_VALUE_0="",
                                   GIT_CONFIG_KEY_1="http.extraHeader", GIT_CONFIG_VALUE_1="")
                    git = subprocess.run(["git","ls-remote","--refs",REMOTE,*refs], env=git_env,
                                         cwd=empty, capture_output=True, check=False, timeout=95)
                path.write_bytes(git.stdout)
                observation.update(exit_code=git.returncode,sha256=hashlib.sha256(git.stdout).hexdigest())
                if git.returncode:
                    raise ValueError("Anonymous git ls-remote failed")
                seen = set()
                for line in git.stdout.decode().splitlines():
                    oid, ref = line.split("\t")
                    if ref not in refs or ref in seen or not HEX.fullmatch(oid):
                        raise ValueError("Malformed or duplicate advertised pull ref")
                    seen.add(ref)
                    n = refs[ref]
                    if n is None:
                        main = oid
                    else:
                        roster[n]["head"] = oid
                absent = sorted(refs.keys()-seen)
                misses.extend(absent)
                observation["missing"] = absent
            finally:
                observation["finished_utc"] = stamp()
                dump(path.with_suffix(".meta.json"),observation)
        dump(directory / "roster.json",roster)
        if not main:
            dump(directory / "missing-refs.json", misses)
            raise ValueError("Canonical main was not advertised")
        nohead = sorted((n for n, row in roster.items() if row["head"] is None), key=int)
        if set(misses) != {f"refs/pull/{n}/head" for n in nohead}:
            raise ValueError("Unclassified missing ref in completed Git listings")
        dump(directory / "nohead.json", nohead)
        report.update(status="complete", main_oid=main, advertised_prs=len(roster) - len(nohead),
                      nohead_count=len(nohead), nohead_basis="PR ref absent from its successful validated ls-remote")
        return roster, main
    except (OSError, ValueError, KeyError, subprocess.SubprocessError) as exc:
        report["error"] = str(exc)
        raise
    finally:
        report["finished_utc"] = stamp()
        dump(report_path,report)


if __name__ == "__main__":
    if sys.argv[1:2] != ["--capture"]:
        raise SystemExit("This component is called by the presence census or its read-only gh shim")
    raise SystemExit(capture_gh(sys.argv[2:]))
