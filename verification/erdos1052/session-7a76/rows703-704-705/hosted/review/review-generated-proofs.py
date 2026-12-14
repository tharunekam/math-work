#!/usr/bin/env python3
"""Independent read-only actual proof review; never invokes Lean."""
import hashlib,json,re,sys,tarfile
from pathlib import Path

def require(value, message):
    if not value:
        raise RuntimeError(message)

def normalized(text):
    return " ".join(text.split())

def statement(text, name):
    match = re.search(r"\btheorem\s+" + re.escape(name) + r"\s*:\s*(.*?)\s*:=", text, re.S)
    require(match is not None, "Unparameterized theorem missing: " + name)
    return normalized(match.group(1))

class LiteralCursor:
    """Parse the emitted Lean cursor independently of the emitter."""
    def __init__(self, text):
        tokens = []
        end = 0
        for match in re.finditer(r"\d+|some|none|[\[\](),⟨⟩]", text):
            require(not text[end:match.start()].strip(), "Unexpected cursor syntax")
            tokens.append(match.group())
            end = match.end()
        require(not text[end:].strip(), "Unexpected cursor suffix")
        self.tokens, self.index = tokens, 0

    def pop(self, expected=None):
        result = self.tokens[self.index]
        self.index += 1
        require(expected is None or result == expected, f"Expected {expected}, got {result}")
        return result

    def natural(self):
        value = self.pop()
        require(value.isdigit(), "Non-natural cursor value")
        return int(value)

    def natlist(self):
        self.pop("[")
        items = []
        if self.tokens[self.index] != "]":
            items.append(self.natural())
            while self.tokens[self.index] == ",":
                self.pop(",")
                items.append(self.natural())
        self.pop("]")
        return items

    def item(self):
        self.pop("(")
        depth = self.natural()
        self.pop(",")
        option = self.pop()
        require(option in {"none", "some"}, "Invalid child option")
        state = None
        if option == "some":
            self.pop("⟨")
            lower = self.natural()
            self.pop(",")
            tags = self.natlist()
            self.pop(",")
            self.pop("⟨")
            numerator = self.natural()
            self.pop(",")
            denominator = self.natural()
            self.pop("⟩")
            self.pop("⟩")
            state = {"lower": lower, "tags": tags, "ratio": [numerator, denominator]}
        self.pop(")")
        return [depth, state]

    def cursor(self):
        self.pop("(")
        self.pop("[")
        pending = []
        if self.tokens[self.index] != "]":
            pending.append(self.item())
            while self.tokens[self.index] == ",":
                self.pop(",")
                pending.append(self.item())
        self.pop("]")
        self.pop(",")
        code = self.natural()
        self.pop(")")
        require(self.index == len(self.tokens), "Extra literal cursor content")
        return [pending, code]


def sha(data):
    return hashlib.sha256(data).hexdigest()

def bound(data, entry):
    require(len(data)==entry['bytes'] and sha(data)==entry['sha256'] and
        hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==entry['git_blob'], 'Source-byte binding differs')

def main():
    archive, output = Path(sys.argv[1]), Path(sys.argv[2])
    pins=json.loads(Path(sys.argv[3]).read_text())
    require(set(pins)=={'activation_commit','publication_commit','run_id','archive_sha256','archive_git_blob','archive_bytes'},'Unexpected receipt pin inventory')
    require(all(re.fullmatch(r'[0-9a-f]{40}',pins[k]) for k in ['activation_commit','publication_commit','archive_git_blob']) and re.fullmatch(r'[0-9a-f]{64}',pins['archive_sha256']) and type(pins['archive_bytes']) is int and pins['archive_bytes']>0,'Invalid immutable receipt pins')
    expected_meta={703:'3116aebd7784a8af6aeeac46642b742f3a3c71ddb08d4cd18fca77b31fbf9518',704:'dcc84e578291078044e6d668f98e152c7b589d139b858687b506a3987ee5c98c',705:'2986ce3ce03a50684de47e9a37301114f46b66d7a2a35720cf81fd0c4e1185b0'}
    expected_contract={703:'5bfa16f5d1759807117f15e17bdc6e0ca90181ee8106aed9dbd96104003c0663',704:'0e5a6e15cf8c8cbe866ce170a2fea1854ec989ce7297e03013c7e53332ed65bf',705:'6b3797ea55e6b7351a5dba3219f119307d7b9f2f686d458f90db9361a9c47838'}
    archive_bytes=archive.read_bytes()
    require(sha(archive_bytes)==pins['archive_sha256'] and len(archive_bytes)==pins['archive_bytes'] and hashlib.sha1(b'blob '+str(len(archive_bytes)).encode()+b'\0'+archive_bytes).hexdigest()==pins['archive_git_blob'],'Wrong immutable archive bytes')
    answers=[]
    with tarfile.open(archive,'r:gz') as tf:
        def read(p):
            m=tf.getmember(p);require(m.isfile(),'Nonregular input');return tf.extractfile(m).read()
        summary=json.loads(read('summary.json'))
        require(summary['status']=='passed' and summary['workflow_commit']==pins['activation_commit'] and str(summary['run_id'])==str(pins['run_id']),'Wrong actual run')
        require([r['row'] for r in summary['rows']]==[703,704,705],'Wrong row inventory')
        require(summary['claim_commit']=='fa6d47d0b10be51f8057bf99f62a86647745c670' and summary['resource_limits']=={'memory_mib':3500,'outer_row_seconds':7200.0,'overall_execution_seconds':16200.0,'packaging_publication_margin_seconds':1800.0,'per_command_seconds':300},'Wrong execution allocation')
        require(summary['execution_elapsed_seconds']<16200,'Overall execution allocation exceeded')
        for row_result in summary['rows']:
            row=row_result['row'];base=f'row{row}/';gen=base+'generated-source/';can=base+'canonical/';prefix=f'lemmas/E1052Session7a76/Row{row}/';ns=f'E1052Session7a76.Row{row}'
            metadata_bytes=read(f'controls/metadata{row}.json');require(sha(metadata_bytes)==expected_meta[row],'Original metadata changed');meta=json.loads(metadata_bytes);original=meta['row']
            trace_bytes=read(gen+f'row{row}-cursors.json');trace=json.loads(trace_bytes)
            result_bytes=read(can+'result.json');result=json.loads(result_bytes);manifest_bytes=read(can+'source-manifest.json');manifest=json.loads(manifest_bytes);reconstruction=json.loads(read(base+'reconstruction-result.json'));commands_bytes=read(can+'commands.json');commands=json.loads(commands_bytes)
            require(result['status']==reconstruction['status']==row_result['status']=='passed' and row_result['exit_code']==reconstruction['canonical_exit_code']==0,'Actual native result failed')
            require(0<row_result['outer_wall_seconds']<=7200 and row_result['outer_wall_seconds']==reconstruction['outer_reconstruction_seconds'] and reconstruction['outer_deadline_from_module_start'] is True and 0<reconstruction['outer_canonical_wall_seconds']<=row_result['outer_wall_seconds'],'Wrong child allocation handoff')
            require(sha(result_bytes)==reconstruction['canonical_receipt_sha256']==row_result['canonical_receipt_sha256'],'Receipt hash chain differs')
            require(sha(manifest_bytes)==result['source_manifest_sha256']==reconstruction['canonical_manifest_sha256'],'Manifest hash chain differs')
            require(manifest['claim_commit']=='fa6d47d0b10be51f8057bf99f62a86647745c670' and manifest['source_commit'] is None and manifest['generation_control_commit']==summary['workflow_commit'],'Source provenance differs')
            require(result['runner_sha256']=='d682b25a76b18663b2508a4cb075140beb35c8e5d0fb87ce702e6252a02ed044' and result['runtime_manifest_sha256']=='58c5e235efa0908e5a04b8d14a8cbdfc308ad8fb8f4ef733ac08eee0b91be99a','Verifier/runtime pin differs')
            require(result['runtime_before']['status']==result['runtime_after']['status']=='passed','Runtime recheck failed')
            require(result['stock_checker_verdict'] is None and result['upstream_publication'] is None,'Out-of-scope verdict')
            packed=int(original['certificate'],16);word=packed>>7;digits=[]
            while word:
                if word&1: digits.append(8);word>>=1
                else: digits.append((word>>1)&1);word>>=2
            code=sum(d*9**i for i,d in enumerate(digits));cut=2**(packed%128);w=original['base'];mode=original['mode'];position=original['original_index']
            require((trace['row'],trace['w'],trace['e'],trace['mode'],trace['position'],trace['packed'],trace['cutoff'])==(row,w,53,mode,position,packed,cut),'Original literal parameters differ')
            require(trace['encoded_actions']==len(digits)==original['encoded_actions'] and {str(d):digits.count(d) for d in [0,1,8]}==original['encoded_histogram'],'Original expanded instructions differ')
            fuels=trace['segment_fuels'];cursors=trace['cursors'];count=len(fuels)
            require(1<=count<=256 and len(cursors)==count+1 and all(type(f) is int and 1<=f<=16 for f in fuels) and all(f==16 for f in fuels[:-1]),'Invalid segment inventory/fuel')
            prefixes=[0]
            for f in fuels: prefixes.append(prefixes[-1]+f)
            actual=prefixes[-1]
            require(len(digits)<=actual<=4096 and trace['actual_actions']==trace['actions']==actual and trace['prefix_actions']==prefixes and trace['zero_code_tail_actions']==actual-len(digits),'Zero-code tail/action accounting differs')
            require(trace['segment_fuel_bound']==16 and trace['generation_action_cap']==4096,'Generation bound differs')
            require(cursors[0]==[[[55,{'lower':2048,'tags':[31,223,607],'ratio':[1,1]}]],code] and cursors[-1]==[[],0],'Initial or exact terminal cursor differs')
            for i,c in enumerate(cursors): require(c[1]==code//9**prefixes[i] and (i==count or bool(c[0])),'Code suffix or intermediate frontier differs')
            probe=trace['terminal_probe'];require(len(probe)==fuels[-1]+1 and probe[0]==cursors[-2] and probe[-1]==[[],0],'Terminal probe differs')
            for i,c in enumerate(probe): require(c[1]==cursors[-2][1]//9**i and (i==fuels[-1] or bool(c[0])),'Terminal probe code/unused fuel differs')
            expected_paths=['PureNumericDefault.lean','lemmas/H3ResidualF2f3/Composition.lean','lemmas/H3SegmentedF2f3/Adapter.lean']+[prefix+x+'.lean' for x in ['Cursors']+[f'Segment{i:02}' for i in range(count)]+['Final']]+[f'review/Row{row}Contract.lean']
            require([e['path'] for e in manifest['sources']]==expected_paths and [e['module'] for e in manifest['sources']]==[p[:-5].replace('/','.') for p in expected_paths],'Exact source inventory differs')
            entries=manifest['sources']+manifest['inputs'];sources={}
            for e in entries:
                b=read(can+'project/'+e['path']);bound(b,e);require(b==read(gen+e['path']),'Generation/canonical source differs');sources[e['path']]=b.decode()
            for field in ['sources_before','sources_after','snapshot_sources_after']:
                require(len(result[field])==len(entries),'Source recheck inventory differs')
                for a,b in zip(result[field],entries):
                    require(all(a[k]==b[k] for k in ['path','bytes','git_blob','sha256']),'Source recheck differs')
                    if 'source_audit' in a: require(a['source_audit']['disallowed_tokens']==[] and a['source_audit']['strict_options_preserved'],'Source audit failed')
            contract=sources[f'review/Row{row}Contract.lean'];require(sha(contract.encode())==expected_contract[row],'Frozen literal contract changed')
            original_text=sources['original/'+original['module']+'.lean'];require(sha(original_text.encode())==original['source_sha256'],'Original source changed')
            require(sha(sources['original/remaining-manifest.json'].encode())==meta['original_manifest']['sha256'],'Original manifest changed')
            cursor_source=sources[prefix+'Cursors.lean'];matches=re.findall(r'(?ms)^def cursor([0-9]+) : Cursor :=\n(.*?)(?=\n(?:def|theorem) |\nend )',cursor_source)
            require([int(i) for i,_ in matches]==list(range(count+1)),'Cursor definitions missing')
            require([LiteralCursor(value.strip()).cursor() for _,value in matches]==cursors,'A complete depth/state/tag/ratio/code literal differs')
            residual=re.search(r'def rowResidual \(c : Cursor\) : Option Nat :=(.*?)\n\nend',cursor_source,re.S).group(1)
            require(normalized(residual)==f'residual WitegSingleExceptions.filter (WitegRawTerminals.valueAt (makeConfig {w} 53 .{mode}).tailCap (WitegDyadicFast.fastTable {w} 53 {cut})) (makeConfig {w} 53 .{mode}) c.1 c.2','Original residual semantics changed')
            for i,f in enumerate(fuels):
                expected=f'theorem segment{i:02} : checkSegment WitegSingleExceptions.filter {w} 53 .{mode} {cut} {f} cursor{i:02} cursor{i+1:02} = true := by decide +kernel'
                require(expected in normalized(sources[prefix+f'Segment{i:02}.lean']),'Exact segment target differs')
            final=sources[prefix+'Final.lean']
            for name in ['position','accepted','closed']: require(statement(final,name)==statement(contract,name+'_exact')==statement(original_text,name),'Exact original theorem type differs')
            chain=['theorem residual_closed : rowResidual cursor00 = some 0 := by calc']
            for i,f in enumerate(fuels): chain.append(f'{"rowResidual cursor00" if i==0 else "_"} = rowResidual cursor{i+1:02} := checkSegment_preserves_residual WitegSingleExceptions.filter {w} 53 .{mode} {cut} {f} cursor{i:02} cursor{i+1:02} segment{i:02}')
            chain.append('_ = some 0 := rfl');require(' '.join(chain) in normalized(final),'Full residual chain differs')
            helper=['residual_singleton','child_splice','decode_succ','advance_preserves_residual','compose_segments','decode_of_advance','decode_of_segment_and_residual','run_of_residual','run_of_advance','test_of_residual','test_of_advance']
            targets=['H3ResidualF2f3.'+x for x in helper]+['H3SegmentedF2f3.'+x for x in ['cachedAdvance_eq','checkSegment_sound','checkSegment_preserves_residual']]+[ns+'.'+x for x in ['initial','cutoff_exact']+[f'segment{i:02}' for i in range(count)]+['residual_closed','position','accepted','closed']]+[ns+'Review.'+x for x in ['position_exact','accepted_exact','closed_exact']]
            require(manifest['axiom_targets']==targets and len(targets)==count+23,'Named axiom inventory differs')
            require(len(commands)==result['commands_passed']==result['commands_total']==2*count+15,'Command coverage differs')
            lean=commands[0]['argv'][0];checker=lean.removesuffix('lean')+'leanchecker';strict=['--trust=0','-j1','-DElab.async=false','-DwarningAsError=true','-M3500'];expected=[('compiler-version',[lean,'--version'],30)]
            for e in manifest['sources']: expected += [('compile-'+e['module'],[lean]+strict+['-o',e['path'][:-5]+'.olean',e['path']],300),('kernel-'+e['module'],[checker,'--verbose',e['module']],300)]
            expected += [('compile-axiom-audit',[lean]+strict+['-o','VerificationAxiomAudit.olean','VerificationAxiomAudit.lean'],300),('kernel-axiom-audit',[checker,'--verbose','VerificationAxiomAudit'],300)]
            for i,(c,e) in enumerate(zip(commands,expected)):
                require(c['index']==i and (c['label'],c['argv'],c['timeout_seconds'])==e,'Actual command/flags differ')
                require(c['exit_code']==0 and c['status']=='passed' and c['failure_reason'] is None and c['rss_limit_mib']==3500 and c['elapsed_seconds']<=c['timeout_seconds'] and c['peak_sampled_group_rss_bytes']<=3500*1024**2,'Actual native gate/resource failure')
                require(set(c['environment'])=={'PATH','LEAN_PATH','LANG','LC_ALL','TMPDIR'},'Unexpected environment')
                streams={}
                for s in ['stdout','stderr']:
                    b=read(can+c[s]['path']);require(len(b)==c[s]['bytes'] and sha(b)==c[s]['sha256'],'Command stream binding differs');streams[s]=b
                require(streams['stderr']==b'','Unexpected stderr')
                if c['label'].startswith('compile-') and c['label']!='compile-axiom-audit': require(streams['stdout']==b'','Unexpected compiler diagnostics')
                if c['label'].startswith('kernel-'): require(streams['stdout']==('replaying '+c['argv'][-1]+'\n').encode(),'Wrong native replay marker')
            reports=[]
            for line in read(can+commands[-2]['stdout']['path']).decode().splitlines():
                match=re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]",line)
                if match: reports.append({'declaration':match[1],'axioms':match[2].split(', ')})
                else:
                    match=re.fullmatch(r"'([^']+)' does not depend on any axioms",line);require(match,'Unrecognized axiom output');reports.append({'declaration':match[1],'axioms':[]})
            require(reports==result['axiom_reports'] and [x['declaration'] for x in reports]==targets and all(set(x['axioms'])<={'propext','Classical.choice','Quot.sound'} for x in reports),'Actual named axiom mismatch')
            answers.append({'row':row,'status':'passed','segments':count,'cursors':count+1,'encoded_actions':len(digits),'actual_actions':actual,'zero_code_tail_actions':actual-len(digits),'last_fuel':fuels[-1],'max_pending':max(len(c[0]) for c in cursors),'every_cursor_field_compared':True,'terminal_probe_checked':True,'modules':count+6,'commands':len(commands),'axiom_reports':len(reports),'trace_sha256':sha(trace_bytes),'manifest_sha256':sha(manifest_bytes),'result_sha256':sha(result_bytes),'commands_sha256':sha(commands_bytes),'peak_rss_bytes':max(c['peak_sampled_group_rss_bytes'] for c in commands),'longest_command_seconds':max(c['elapsed_seconds'] for c in commands)})
    report={'status':'passed','scope':'Only exact original rows703/704/705; no whole-H3, stock or upstream verdict','session_id':'sess-20261214-0603-7a76','reviewer':'/root/audit_swarm','run_id':pins['run_id'],'activation_commit':pins['activation_commit'],'publication_commit':pins['publication_commit'],'archive_sha256':sha(archive_bytes),'lean_rerun':False,'review_script_sha256':sha(Path(__file__).read_bytes()),'rows':answers,'binary_member_audit':'Separate review owned by lean_setup; no completion claim made here'}
    output.write_text(json.dumps(report,indent=2,sort_keys=True)+'\n');print(json.dumps(report,indent=2,sort_keys=True))

if __name__=='__main__': main()
