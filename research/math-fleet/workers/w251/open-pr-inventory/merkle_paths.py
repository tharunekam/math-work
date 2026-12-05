"""Recover complete changed-path vectors from authenticated native Git trees.

The comparison endpoints are caller-selected exact commits or root trees.
Results have the same path set as recursive git diff-tree --no-renames.
Paths are byte-sorted, decoded using UTF-8 with surrogateescape. An incomplete
record exposes no partial vector. Pass remote=None for strictly offline use.

Explicit fetches request deduplicated object IDs with tree:0, and update no
refs or FETCH_HEAD. Equal authenticated directory IDs prune their subtrees.
Only commit and changed-directory tree bodies are required. Leaf blobs and
submodule commit bodies are never read.

deadline, when provided, is an absolute time.monotonic() value. Subprocesses,
tree parsing and frontier traversal observe it. read_timeout and fetch_timeout
also cap individual native operations independently. Fully completed records survive
a deadline; records with outstanding authenticated comparisons fail closed.
"""

from __future__ import annotations

import hashlib
import math
import os
import re
import signal
import subprocess
import time
from collections import OrderedDict, defaultdict
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class PathResult:
    paths: tuple[str, ...] | None
    errors: tuple[str, ...] = ()

    @property
    def complete(self) -> bool:
        return self.paths is not None


class ObjectError(ValueError):
    pass


class _OperationTimeout(ObjectError):
    pass


class _DeadlineReached(Exception):
    pass


_TREE = b"40000"
_LEAVES = {b"100644", b"100755", b"120000", b"160000"}


def _parse_tree(raw, hash_bytes, checkpoint):
    """Git orders directory names as if they had a trailing slash."""
    entries = {}
    pos = 0
    previous = None
    while pos < len(raw):
        if len(entries) % 256 == 0:
            checkpoint()
        space = raw.find(b" ", pos)
        nul = raw.find(b"\0", space + 1) if space >= 0 else -1
        if space < pos or nul < 0 or nul + 1 + hash_bytes > len(raw):
            raise ObjectError("malformed tree entry")
        mode, name = raw[pos:space], raw[space + 1:nul]
        if mode != _TREE and mode not in _LEAVES:
            raise ObjectError("unsupported tree mode " + repr(mode))
        if not name or b"/" in name or name in (b".", b"..") or name in entries:
            raise ObjectError("invalid or duplicate tree entry name")
        order = name + (b"/" if mode == _TREE else b"\0")
        if previous is not None and order <= previous:
            raise ObjectError("tree entries are out of Git order")
        previous = order
        end = nul + 1 + hash_bytes
        oid = raw[nul + 1:end].hex()
        if not int(oid, 16):
            raise ObjectError("null object ID in tree")
        entries[name] = (mode, oid)
        pos = end
    return entries


def run_process(command, *, input=None, timeout=None, env=None):
    """Capture byte output from a native command with bounded timeout cleanup.

    Return CompletedProcess even for nonzero exits. On expiry, request
    descendant termination and raise subprocess.TimeoutExpired. Timeout covers
    startup and communication; teardown has its own bounded waits.
    """
    if timeout is not None and timeout <= 0:
        raise subprocess.TimeoutExpired(command, timeout)
    expires = None if timeout is None else time.monotonic() + timeout
    p = subprocess.Popen(command, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                         stderr=subprocess.PIPE, env=env,
                         start_new_session=(os.name == "posix"))
    remaining = None if expires is None else max(0, expires - time.monotonic())
    try:
        stdout, stderr = p.communicate(input, timeout=remaining)
    except subprocess.TimeoutExpired as exc:
        if os.name == "posix":
            try:
                os.killpg(p.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
        else:
            taskkill = Path(os.environ.get("SystemRoot", "C:/Windows")) / "System32" / "taskkill.exe"
            try:
                subprocess.run([str(taskkill), "/PID", str(p.pid), "/T", "/F"],
                               stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                               timeout=2, check=False)
            except (OSError, subprocess.TimeoutExpired):
                pass
        if p.poll() is None:
            try:
                p.kill()
            except ProcessLookupError:
                pass
        try:
            stdout, stderr = p.communicate(timeout=2)
            exc.output, exc.stderr = stdout, stderr
        except subprocess.TimeoutExpired:
            try:
                p.wait(timeout=1)
            except subprocess.TimeoutExpired:
                pass
        raise
    return subprocess.CompletedProcess(p.args, p.returncode, stdout, stderr)


class _Objects:
    def __init__(self, repo, remote, batch_size, stats, cache_bytes, deadline,
                 read_timeout, fetch_timeout):
        self.git = ["git", "-C", str(Path(repo))]
        self.env = dict(os.environ, LC_ALL="C", GIT_NO_REPLACE_OBJECTS="1",
                        GIT_NO_LAZY_FETCH="1", GIT_TERMINAL_PROMPT="0")
        self.remote = remote
        self.batch_size = batch_size
        self.stats = stats
        self.cache_bytes = cache_bytes
        self.deadline = deadline
        self.read_timeout = read_timeout
        self.fetch_timeout = fetch_timeout
        self.cache_size = 0
        self.cache = OrderedDict()
        self.present = set()
        self.missing = set()
        self.invalid = {}
        fmt = self.run(["rev-parse", "--show-object-format"])
        if fmt.returncode or fmt.stdout.strip() not in (b"sha1", b"sha256"):
            raise ObjectError("cannot determine repository storage hash format")
        self.format = fmt.stdout.strip().decode("ascii")
        self.width = hashlib.new(self.format).digest_size

    def checkpoint(self):
        if self.deadline is not None and time.monotonic() >= self.deadline:
            raise _DeadlineReached("deadline reached")

    def bump(self, key, amount=1):
        self.stats[key] = self.stats.get(key, 0) + amount

    def run(self, args, stdin=None, timeout=None):
        self.checkpoint()
        limit = self.read_timeout if timeout is None else timeout
        remaining = limit if self.deadline is None else min(limit, max(0, self.deadline - time.monotonic()))
        try:
            return run_process(self.git + args, input=stdin, timeout=remaining, env=self.env)
        except subprocess.TimeoutExpired as exc:
            if self.deadline is not None and time.monotonic() >= self.deadline:
                raise _DeadlineReached("deadline reached during native Git operation") from exc
            self.bump("operation_timeouts")
            raise _OperationTimeout("native Git operation exceeded " + str(limit) + " seconds") from exc

    def oid(self, value):
        if not isinstance(value, str) or not re.fullmatch(
                "[0-9a-fA-F]{" + str(2 * self.width) + "}", value):
            raise ObjectError("expected a full " + self.format + " object ID")
        if not int(value, 16):
            raise ObjectError("null object ID")
        return value.lower()

    def probe(self, ids):
        """Only positive, correctly framed local object-header replies count."""
        if not ids:
            return set()
        try:
            p = self.run(["cat-file", "--batch-check"], ("\n".join(ids) + "\n").encode("ascii"))
        except (OSError, _OperationTimeout):
            return set()
        found = set()
        for expected, line in zip(ids, p.stdout.splitlines()):
            fields = line.split(b" ")
            if (len(fields) == 3 and fields[0] == expected.encode("ascii")
                    and fields[1] in (b"commit", b"tree", b"blob", b"tag")
                    and fields[2].isdigit()):
                found.add(expected)
        return found

    def fetch_group(self, ids):
        """Retry unresolved wants separately when one want rejects a batch."""
        self.checkpoint()
        self.bump("fetch_batches")
        self.bump("fetch_wants", len(ids))
        try:
            self.run(["fetch", "--quiet", "--no-tags", "--no-write-fetch-head",
                      "--recurse-submodules=no", "--refmap=", "--filter=tree:0", "--stdin",
                      "--", self.remote], ("\n".join(ids) + "\n").encode("ascii"),
                     timeout=self.fetch_timeout)
        except _OperationTimeout:
            self.bump("fetch_timeouts")
        except OSError:
            pass
        # A failed fetch may still have installed some complete native objects.
        found = self.probe(ids)
        self.present.update(found)
        remaining = [oid for oid in ids if oid not in found]
        if not remaining:
            return
        if len(ids) == 1:
            self.missing.add(ids[0])
            return
        if len(remaining) == 1:
            self.fetch_group(remaining)
        else:
            split = len(remaining) // 2
            self.fetch_group(remaining[:split])
            self.fetch_group(remaining[split:])

    def ensure(self, ids):
        new = sorted(set(ids) - self.present - self.missing)
        for first in range(0, len(new), self.batch_size):
            self.checkpoint()
            batch = new[first:first + self.batch_size]
            found = self.probe(batch)
            self.present.update(found)
            missing = [oid for oid in batch if oid not in found]
            if not missing:
                continue
            if self.remote is None:
                self.missing.update(missing)
            else:
                self.bump("unique_fetch_wants", len(missing))
                self.fetch_group(missing)

    def raw(self, oid, kind):
        p = self.run(["cat-file", "--batch"], oid.encode("ascii") + b"\n")
        header, sep, payload = p.stdout.partition(b"\n")
        fields = header.split(b" ")
        if (p.returncode or not sep or len(fields) != 3
                or fields[0] != oid.encode("ascii") or fields[1] != kind
                or not fields[2].isdigit()):
            raise ObjectError("unexpected object type or unreadable native object")
        size = int(fields[2])
        if len(payload) != size + 1 or payload[-1:] != b"\n":
            raise ObjectError("truncated native object")
        body = payload[:-1]
        h = hashlib.new(self.format)
        h.update(kind + b" " + str(size).encode("ascii") + b"\0")
        h.update(body)
        if h.hexdigest() != oid:
            raise ObjectError("native object hash mismatch")
        self.bump("hashed_" + kind.decode("ascii") + "s")
        return body

    def get(self, oid, kind):
        self.checkpoint()
        key = (oid, kind)
        if oid in self.missing:
            raise ObjectError(oid + " is unavailable")
        if key in self.invalid:
            raise ObjectError(self.invalid[key])
        if key in self.cache:
            value, _ = self.cache[key]
            self.cache.move_to_end(key)
            return value
        try:
            body = self.raw(oid, kind)
            if kind == b"commit":
                first = body.partition(b"\n")[0]
                if not first.startswith(b"tree "):
                    raise ObjectError("missing tree header in commit")
                value = self.oid(first[5:].decode("ascii"))
                weight = 256
            else:
                value = _parse_tree(body, self.width, self.checkpoint)
                weight = len(body) + 384 * len(value) + 256
        except (OSError, ValueError) as exc:
            msg = oid + ": " + str(exc)
            self.invalid[key] = msg
            raise ObjectError(msg) from exc
        if weight <= self.cache_bytes:
            while self.cache and self.cache_size + weight > self.cache_bytes:
                _, (_, old_weight) = self.cache.popitem(last=False)
                self.cache_size -= old_weight
            self.cache[key] = (value, weight)
            self.cache_size += weight
        return value


def _paths(repo, remote, pairs, *, commit, batch_size, cache_bytes, stats, deadline,
           read_timeout, fetch_timeout):
    if batch_size < 1 or cache_bytes < 0:
        raise ValueError("batch_size must be positive and cache_bytes nonnegative")
    if any(not math.isfinite(value) or value <= 0 for value in (read_timeout, fetch_timeout)):
        raise ValueError("native operation timeouts must be positive and finite")
    if deadline is not None and not math.isfinite(deadline):
        raise ValueError("deadline must be a finite absolute monotonic time")
    paths = {key: set() for key in pairs}
    pending = {key: 1 for key in pairs}
    fail = {}
    try:
        db = _Objects(repo, remote, batch_size, {} if stats is None else stats,
                      cache_bytes, deadline, read_timeout, fetch_timeout)
    except (OSError, ValueError, _DeadlineReached) as exc:
        return {key: PathResult(None, (str(exc),)) for key in pairs}
    try:
        roots = {}
        for key, pair in pairs.items():
            db.checkpoint()
            try:
                old, new = pair
                roots[key] = (db.oid(old), db.oid(new))
            except (TypeError, ValueError) as exc:
                fail[key] = str(exc)
        db.ensure(oid for pair in roots.values() for oid in pair)
        wave = defaultdict(list)
        for key, (old, new) in roots.items():
            try:
                if commit:
                    old, new = db.get(old, b"commit"), db.get(new, b"commit")
                elif old == new:
                    # Tree-input roots have no authenticated parent.
                    db.get(old, b"tree")
                if old != new:
                    wave[old, new].append((key, b""))
                else:
                    pending[key] = 0
                    db.bump("equal_tree_pairs")
            except ObjectError as exc:
                fail[key] = str(exc)

        while wave:
            db.checkpoint()
            db.ensure(oid for pair in wave for oid in pair if oid is not None)
            later = defaultdict(list)
            for (old, new), destinations in wave.items():
                db.checkpoint()
                live = [(key, prefix) for key, prefix in destinations if key not in fail]
                if not live:
                    continue
                try:
                    left = db.get(old, b"tree") if old is not None else {}
                    right = db.get(new, b"tree") if new is not None else {}
                except ObjectError as exc:
                    for key, prefix in live:
                        fail[key] = repr(prefix.decode("utf-8", "surrogateescape")) + ": " + str(exc)
                    continue
                for index, name in enumerate(left.keys() | right.keys()):
                    if index % 256 == 0:
                        db.checkpoint()
                    a, b = left.get(name), right.get(name)
                    if a == b:
                        if a[0] == _TREE:
                            db.bump("equal_tree_pairs")
                        continue
                    atree = a is not None and a[0] == _TREE
                    btree = b is not None and b[0] == _TREE
                    if (a is not None and not atree) or (b is not None and not btree):
                        for key, prefix in live:
                            paths[key].add(prefix + name)
                    if atree or btree:
                        child_pair = (a[1] if atree else None, b[1] if btree else None)
                        for key, prefix in live:
                            later[child_pair].append((key, prefix + name + b"/"))
                            pending[key] += 1
                for key, _ in live:
                    pending[key] -= 1
            wave = later
    except _DeadlineReached as exc:
        db.bump("deadline_reached")
        for key, count in pending.items():
            if count:
                fail.setdefault(key, str(exc))
    return {key: (PathResult(None, (fail[key],)) if key in fail else
                  PathResult(tuple(p.decode("utf-8", "surrogateescape") for p in sorted(value))))
            for key, value in paths.items()}


def compare_commit_pairs(repo, remote, pairs, *, batch_size=64, cache_bytes=32 << 20,
                         stats=None, deadline=None, read_timeout=30, fetch_timeout=120):
    """Diff caller-selected exact commits without choosing or changing merge bases."""
    return _paths(repo, remote, pairs, commit=True, batch_size=batch_size,
                  cache_bytes=cache_bytes, stats=stats, deadline=deadline,
                  read_timeout=read_timeout, fetch_timeout=fetch_timeout)


def compare_tree_pairs(repo, remote, pairs, *, batch_size=64, cache_bytes=32 << 20,
                       stats=None, deadline=None, read_timeout=30, fetch_timeout=120):
    """Diff exact root trees; unavailable or unverified inputs fail their records."""
    return _paths(repo, remote, pairs, commit=False, batch_size=batch_size,
                  cache_bytes=cache_bytes, stats=stats, deadline=deadline,
                  read_timeout=read_timeout, fetch_timeout=fetch_timeout)
