"""Exercise the immutable production readers against loopback HTTP response fixtures."""
import argparse
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import os
from pathlib import Path
import runpy
from threading import Thread
from urllib.parse import parse_qs, urlsplit
from unittest.mock import patch


def main(publisher_file, detector_file, packet_file):
    detector = runpy.run_path(str(detector_file))
    pub, paths = detector["inputs"](publisher_file, packet_file)
    w251, sid, entry, source, digest, control = [detector[k] for k in ("W251","SID","ENTRY","BLOB","SHA256","PR_PATH")]
    hit = sorted(paths)[0]
    requests = []

    class Fixture(BaseHTTPRequestHandler):
        def log_message(self, *args):
            pass

        def reply(self, code, body):
            data = json.dumps(body).encode()
            self.send_response(code)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)

        def do_GET(self):
            url = urlsplit(self.path)
            query = parse_qs(url.query)
            opts = self.server.case
            requests.append((url.path, query))
            if url.path == "/api/submissions/" + sid:
                row = {"seq":43838, "path":w251, "handle":"tharunekam", "entryHash":entry, "submission":sid,
                       "gitBlob":opts.get("source",source), "sha256":digest, "state":opts.get("receipt_state","queued")}
                self.reply(opts.get("ledger_http",200), {"handle":"tharunekam","id":sid,"state":"live","receipts":[row]})
                return
            if query.get("view") != ["earliest"] or len(query.get("paths",[])) != 1:
                self.reply(400,{})
                return
            asked = set(query["paths"][0].split(","))
            if url.path == "/api/queue" and asked in ({w251}, paths | {w251}):
                rows = {}
                if opts.get("signed_control",True):
                    rows[w251] = {"seq":opts.get("seq",43838), "submission":sid}
                if opts.get("target") and hit in asked:
                    rows[hit] = {"seq":50000}
                code = opts.get("specific_http",200) if asked == {w251} else opts.get("queue_http",200)
                self.reply(code, {"earliest":rows, "live":opts.get("live",True), "enabled":True})
                return
            if url.path == "/api/pending" and query.get("by") == ["tharunekam"] and asked == paths | {control}:
                rows = {control:{"pr":opts.get("pr",149983), "by":"jhkchan"}}
                if opts.get("target"):
                    rows[hit] = {"pr":50001, "by":"tharunekam"}
                self.reply(opts.get("pending_http",200), {"earliest":rows})
                return
            self.reply(400,{})

    cases = [
        ("empty", {}, ("verified","complete_empty","complete_empty")),
        ("occupied", {"target":True}, ("verified","occupied","occupied")),
        ("service_failures", {"ledger_http":503,"queue_http":503,"pending_http":503},
         ("unavailable","unavailable","unavailable")),
        ("source_mismatch", {"source":"0"*40}, ("unavailable","inconclusive_control","complete_empty")),
        ("wrong_signed_sequence", {"seq":43839}, ("verified","inconclusive_control","complete_empty")),
        ("wrong_positive_pr", {"pr":149984}, ("verified","complete_empty","inconclusive_control")),
        ("noninteger_positive_pr", {"pr":"149983"}, ("verified","complete_empty","unavailable")),
        ("signed_control_missing", {"signed_control":False}, ("verified","inconclusive_control","complete_empty")),
        ("signed_not_live", {"live":False}, ("verified","unavailable","complete_empty")),
        ("specific_control_fails", {"specific_http":503}, ("verified","inconclusive_control","complete_empty")),
        ("known_hits_with_bad_controls", {"target":True,"source":"0"*40,"pr":149984}, ("unavailable","occupied","occupied")),
        ("terminal_receipt", {"receipt_state":"accepted"}, ("verified","complete_empty","complete_empty")),
    ]
    if len(paths) != 13:
        raise ValueError("Wrong W116 fixture path count")
    # All three pinned functions share the deployed module globals. Redirect network reads to loopback only.
    g = pub["site_request"].__globals__
    if not (g is pub["earlier_paths"].__globals__ and g is pub["site_earliest"].__globals__):
        raise ValueError("The production readers do not share one site origin")
    original = g["SITE"]
    with patch.dict(os.environ, {"NO_PROXY":"127.0.0.1,localhost", "no_proxy":"127.0.0.1,localhost"}), \
            ThreadingHTTPServer(("127.0.0.1",0),Fixture) as server:
        g["SITE"] = "http://127.0.0.1:" + str(server.server_port)
        thread = Thread(target=server.serve_forever,daemon=True)
        thread.start()
        try:
            for name, opts, expected in cases:
                server.case = opts
                requests.clear()
                result = detector["collect"](pub, paths)
                got = tuple(result[key]["status"] for key in ("w251","signed_priority","legacy_pr_priority"))
                if got != expected or result["filing_authorized"] is not False:
                    raise ValueError(f"{name}: expected {expected}, got {result}")
                if not any(path == "/api/pending" for path,_ in requests):
                    raise ValueError("Pinned legacy reader did not use the loopback fixture")
                if opts.get("target") and not (hit in result["signed_priority"]["w116_hits"]
                        and result["legacy_pr_priority"]["w116_hits"].get(hit) == 50001):
                    raise ValueError("An observed target collision was dropped")
                if name == "terminal_receipt" and result["w251"]["state"] != "accepted":
                    raise ValueError("The independently verified W251 state was dropped")
        finally:
            g["SITE"] = original
            server.shutdown()
            thread.join()
    print(json.dumps({"result":"passed","native_http_fixtures":len(cases),"cases":[c[0] for c in cases]}))


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("publisher", type=Path)
    ap.add_argument("detector", type=Path)
    ap.add_argument("ready", type=Path)
    args = ap.parse_args()
    main(args.publisher,args.detector,args.ready)
