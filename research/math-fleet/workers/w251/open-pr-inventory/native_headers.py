"""Certify a unique Git merge base from retained commit headers, without fetching.

Build one BaseAncestry per distinct base. Keep GitHeaders open across many heads.
The returned certificate applies only to the two exact commits. An exception
means the comparison is unresolved, never that an endpoint is absent.
"""
from collections import OrderedDict
from dataclasses import dataclass
import hashlib
import os
import re
import subprocess


OID = re.compile(r"[0-9a-f]{40}\Z")


class Unavailable(ValueError):
    """Required objects or an unambiguous comparison could not be established."""


class MissingHeader(Unavailable):
    """Controller may batch-fetch this exact commit and retry."""
    def __init__(self, oid):
        self.oid = oid
        super().__init__("missing Git commit: " + oid)


def check_oid(oid):
    if not isinstance(oid, str) or OID.fullmatch(oid) is None:
        raise Unavailable("invalid SHA-1 Git object ID")
    return oid


@dataclass(frozen=True)
class CommitHeader:
    tree: str
    parents: tuple


def parse_header(oid, raw):
    check_oid(oid)
    digest = hashlib.sha1(b"commit " + str(len(raw)).encode("ascii") + b"\0")
    digest.update(raw)
    if digest.hexdigest() != oid:
        raise Unavailable("commit object hash mismatch: " + oid)
    header, sep, _ = raw.partition(b"\n\n")
    if not sep or b"\0" in header:
        raise Unavailable("invalid commit header: " + oid)
    lines = header.split(b"\n")
    if not lines[0].startswith(b"tree "):
        raise Unavailable("missing root tree: " + oid)
    try:
        tree = check_oid(lines[0][5:].decode("ascii"))
        parents = []
        i = 1
        while i < len(lines) and lines[i].startswith(b"parent "):
            parents.append(check_oid(lines[i][7:].decode("ascii")))
            i += 1
    except UnicodeError as exc:
        raise Unavailable("non-ASCII object ID in " + oid) from exc
    if len(set(parents)) != len(parents) or any(line.startswith((b"tree ", b"parent ")) for line in lines[i:]):
        raise Unavailable("noncanonical tree/parent headers: " + oid)
    return CommitHeader(tree, tuple(parents))


class GitHeaders:
    """Read SHA-bound raw commit objects through one local cat-file process."""
    def __init__(self, repository, *, max_cached=16384, max_bytes=4 << 20):
        if max_cached < 1 or max_bytes < 1:
            raise ValueError("invalid header cache or object byte limit")
        self.repository = repository
        self.max_cached = max_cached
        self.max_bytes = max_bytes
        self.cache = OrderedDict()
        self.process = None

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.close()

    def close(self):
        p, self.process = self.process, None
        if p is not None:
            p.kill()
            p.wait()
            p.stdin.close()
            p.stdout.close()

    def read(self, oid):
        check_oid(oid)
        if oid in self.cache:
            self.cache.move_to_end(oid)
            return self.cache[oid]
        try:
            if self.process is None:
                env = {**os.environ, "GIT_NO_REPLACE_OBJECTS": "1", "GIT_NO_LAZY_FETCH": "1",
                       "GIT_GRAFT_FILE": os.devnull, "GIT_TERMINAL_PROMPT": "0", "GIT_ALLOW_PROTOCOL": ""}
                self.process = subprocess.Popen(
                    ["git", "-C", str(self.repository), "-c", "protocol.allow=never", "cat-file", "--batch"],
                    stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, env=env)
            p = self.process
            p.stdin.write(oid.encode("ascii") + b"\n")
            p.stdin.flush()
            header = p.stdout.readline(160).split()
            if len(header) == 2 and header[1] == b"missing":
                raise MissingHeader(oid)
            if len(header) != 3 or header[:2] != [oid.encode("ascii"), b"commit"] or not header[2].isdigit():
                self.close()
                raise Unavailable("invalid cat-file response or non-commit: " + oid)
            size = int(header[2])
            if size > self.max_bytes:
                self.close()
                raise Unavailable("commit exceeds byte limit: " + oid)
            raw = p.stdout.read(size)
            if len(raw) != size or p.stdout.read(1) != b"\n":
                self.close()
                raise Unavailable("truncated Git commit: " + oid)
        except (OSError, subprocess.SubprocessError) as exc:
            self.close()
            raise Unavailable("local Git object read failed: " + str(exc)) from exc
        result = parse_header(oid, raw)
        self.cache[oid] = result
        if len(self.cache) > self.max_cached:
            self.cache.popitem(last=False)
        return result


@dataclass(frozen=True, init=False)
class BaseAncestry:
    """Complete raw-parent closure of one tip. Construct via build_base only."""
    tip: str
    reachable: frozenset

    @property
    def ancestors(self):
        return self.reachable


def build_base(tip, headers, *, max_commits=500000, previous=None):
    """Reuse an earlier closure only after its exact tip is reached."""
    check_oid(tip)
    if max_commits < 1:
        raise ValueError("invalid base commit budget")
    if previous is not None and not isinstance(previous, BaseAncestry):
        raise TypeError("previous must be a certified BaseAncestry")
    reached = set()
    stack = [tip]
    while stack:
        oid = stack.pop()
        if oid in reached:
            continue
        if previous is not None and oid == previous.tip:
            if len(previous.reachable) > max_commits:
                raise Unavailable("base ancestry budget exhausted")
            reached.update(previous.reachable)
        else:
            if len(reached) >= max_commits:
                raise Unavailable("base ancestry budget exhausted before " + oid)
            stack.extend(headers.read(oid).parents)
            reached.add(oid)
        if len(reached) > max_commits:
            raise Unavailable("base ancestry budget exhausted")
    result = object.__new__(BaseAncestry)
    object.__setattr__(result, "tip", tip)
    object.__setattr__(result, "reachable", frozenset(reached))
    return result


@dataclass(frozen=True)
class Certificate:
    base: str
    head: str
    merge_base: str
    ahead: int
    merge_base_tree: str
    head_tree: str
    frontier: tuple


def certify(base, head, headers, *, max_head=2048, max_frontier=16, max_dominance=8192):
    """Find the unique best common ancestor or raise Unavailable.

    The base closure is complete. Walking the head only outside that closure
    gives its exact ahead count. Every common ancestor is below a first point
    of contact with the base, so a frontier member above all others is exactly
    the unique best common ancestor. Ambiguous merge bases stay unresolved.
    """
    if not isinstance(base, BaseAncestry):
        raise TypeError("base must be a certified BaseAncestry")
    check_oid(head)
    if min(max_head, max_dominance) < 0 or max_frontier < 1:
        raise ValueError("invalid head or frontier budget")
    outside, frontier = set(), set()
    stack = [head]
    while stack:
        oid = stack.pop()
        if oid in base.reachable:
            frontier.add(oid)
            if len(frontier) > max_frontier:
                raise Unavailable("merge frontier exceeds budget")
        elif oid not in outside:
            if len(outside) >= max_head:
                raise Unavailable("head-only ancestry budget exhausted before " + oid)
            stack.extend(headers.read(oid).parents)
            outside.add(oid)
    if not frontier:
        raise Unavailable("no common ancestor")
    if len(frontier) == 1:
        common = next(iter(frontier))
    else:
        common = None
        expanded = 0
        for candidate in sorted(frontier):
            needed = frontier - {candidate}
            todo = [candidate]
            visited = set()
            while todo and needed:
                oid = todo.pop()
                if oid in visited:
                    continue
                visited.add(oid)
                needed.discard(oid)
                if not needed:
                    break
                if expanded >= max_dominance:
                    raise Unavailable("frontier dominance budget exhausted")
                expanded += 1
                todo.extend(headers.read(oid).parents)
            if not needed:
                common = candidate
                break
        if common is None:
            raise Unavailable("multiple incomparable best common ancestors")
    return Certificate(base.tip, head, common, len(outside), headers.read(common).tree,
                       headers.read(head).tree, tuple(sorted(frontier)))


def certify_linear_tip(base, head, headers, *, max_head=128):
    """Fast path with no base cache: trust only a literal raw chain to base."""
    check_oid(base)
    check_oid(head)
    if max_head < 0:
        raise ValueError("invalid head budget")
    current = head
    count = 0
    while current != base:
        if count >= max_head:
            raise Unavailable("literal chain did not reach the base within budget")
        parents = headers.read(current).parents
        if len(parents) != 1:
            raise Unavailable("literal chain ended or branched before the base")
        current, = parents
        count += 1
    return Certificate(base, head, base, count, headers.read(base).tree, headers.read(head).tree, (base,))


def native_git(repository, *args, data=None, timeout=60):
    """Bounded native Git read with replacements, grafts and network disabled."""
    env = {**os.environ, "GIT_NO_REPLACE_OBJECTS": "1", "GIT_NO_LAZY_FETCH": "1",
           "GIT_GRAFT_FILE": os.devnull, "GIT_TERMINAL_PROMPT": "0", "GIT_ALLOW_PROTOCOL": ""}
    try:
        p = subprocess.run(["git", "-C", str(repository), "-c", "protocol.allow=never", *args],
                           input=data, capture_output=True, timeout=timeout, env=env)
    except (OSError, subprocess.SubprocessError) as exc:
        raise Unavailable("native Git read failed: " + str(exc)) from exc
    if p.returncode:
        raise Unavailable("native Git returned " + str(p.returncode) + ": " +
                          p.stderr.decode("utf-8", "replace")[-240:])
    return p.stdout
