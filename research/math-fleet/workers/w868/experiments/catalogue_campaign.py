"""Run the bounded catalogue campaign through the existing serialized Lean queue.

This process generates one finite batch at a time, submits ordinary source files,
and waits for a matching source-bound native receipt. It never launches Lean or
changes remote repositories. Compiled imports are retained. Low disk space is
reported before another source batch is allocated.
"""
from pathlib import Path
import hashlib
import json
import shutil
import subprocess
import sys
import time

WORKER = Path(__file__).resolve().parents[1]
BASE = Path((WORKER/'ci/kernel/work-path').read_text().strip())
PACKET = BASE/'critical-sat/cover-nine-packet'
QUEUE = BASE/'certificate-queue'
OUTPUTS = BASE/'recorded-native-outputs'
CAMPAIGN = BASE/'critical-sat/catalogue-campaign'
CAMPAIGN.mkdir(exist_ok=True,parents=True)
STATE = CAMPAIGN/'state.json'
LOG = CAMPAIGN/'campaign.log'
CLOSE = CAMPAIGN/'stop-requested'
GENERATED = CAMPAIGN/'sources'
GENERATED.mkdir(exist_ok=True)


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def log(message):
    line=time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime())+' '+message
    with LOG.open('a') as f:f.write(line+'\n')
    print(line,flush=True)


def save(state):
    p=STATE.with_suffix('.pending');p.write_text(json.dumps(state,indent=2)+'\n');p.replace(STATE)


class Receipts:
    def __init__(self):
        self.seen={};self.passed={};self.failed={}

    def refresh(self):
        for p in OUTPUTS.glob('*.json'):
            stamp=p.stat().st_mtime_ns
            if self.seen.get(p)==stamp:continue
            self.seen[p]=stamp
            try:r=json.loads(p.read_text())
            except (OSError,json.JSONDecodeError):continue
            key=(r.get('module'),r.get('sha256'))
            r['receipt_path']=str(p)
            strict='-DwarningAsError=true' in r.get('command',[])
            native='4.33.1' in r.get('compiler','')
            if r.get('passed') is True and r.get('lean_exit')==0 and r.get('source_identical') is True and strict and native:
                self.passed[key]=r
            elif r.get('lean_exit') is not None:self.failed[key]=r

    def wait_existing(self,module,source):
        announced=False
        while not CLOSE.exists():
            self.refresh();key=(module,digest(source))
            if key in self.passed:return self.passed[key]
            if not announced:log('waiting for prerequisite '+module);announced=True
            time.sleep(20)
        raise RuntimeError('explicit stop requested')

    def ensure(self,module,source):
        source=Path(source).resolve();sha=digest(source);key=(module,sha)
        stem='09-campaign-'+module.split('.')[-1].lower()
        slug=stem[3:]+'-'+sha[:12]
        request=QUEUE/(stem+'.json')
        submitted=False
        announced_failures=set()
        while not CLOSE.exists():
            self.refresh()
            if key in self.passed:
                r=self.passed[key];log('passed '+module+' sha256 '+sha+' elapsed '+str(r.get('elapsed_seconds')))
                return {'module':module,'source':str(source),'sha256':sha,'receipt_path':r['receipt_path']}
            if key in self.failed:
                r=self.failed[key]
                receipt_path=r['receipt_path']
                if receipt_path not in announced_failures:
                    log('native replay requires repair or a separately scheduled retry '+module+
                        ' receipt '+receipt_path)
                    announced_failures.add(receipt_path)
                # The compiler owner diagnoses and schedules a fresh, uniquely
                # named retry. Preserve failed receipts and avoid resubmitting
                # the same resource-heavy job automatically.
                time.sleep(20)
                continue
            if not submitted:
                if not request.exists():
                    p=request.with_suffix('.pending')
                    p.write_text(json.dumps({'module':module,'source':str(source),'slug':slug}))
                    p.replace(request);log('submitted '+module+' sha256 '+sha)
                submitted=True
            time.sleep(20)
        raise RuntimeError('explicit stop requested')


def run_generator(name,*args):
    command=[sys.executable,str(WORKER/'r2'/name),*map(str,args)]
    result=subprocess.run(command,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError('generation failed '+name+'\n'+result.stdout)


def space_for_batch():
    announced=False
    while shutil.disk_usage(BASE).free < 32*2**20:
        if not announced:
            log('source generation waiting for build-space recovery; imported oleans retained')
            announced=True
        if CLOSE.exists():raise RuntimeError('explicit stop requested')
        time.sleep(30)


def write_module(name,imports,body,prints):
    path=GENERATED/(name+'.lean')
    text='\n'.join(['module','prelude',*('public import W868Draft.'+m for m in imports),'',
        'set_option maxRecDepth 65536','set_option maxHeartbeats 0','',
        '@[expose] public section','',body,'',*('#print axioms '+p for p in prints),''])
    path.write_text(text)
    return path


def balanced_join(names):
    if len(names)==1:return names[0]
    middle=len(names)//2
    return '(joinRange '+balanced_join(names[:middle])+' '+balanced_join(names[middle:])+')'


def assembly(order,blocks):
    parent_count,target_count=(685,6431) if order==8 else (6431,14664)
    n=order-1;mask_count=1<<n;allow='false' if order==8 else 'true'
    namespace=f'W868.NineCatalogue.Stage{order}Coverage'
    lines=[f'namespace {namespace}','','open W868.SevenFamily','',
        f'def parentAt (k : Nat) : Fin {parent_count} := ⟨k%{parent_count},Nat.mod_lt _ (by decide)⟩','',
        'def P (k : Nat) : Prop :=',f'  ∀ m : Fin {mask_count}, HasFour (extension {n} (table{n} (parentAt k)) m.val) ∨',
        f'    ({allow}=true ∧ ThreeColourable (extension {n} (table{n} (parentAt k)) m.val)) ∨',
        f'    ∃ i, Represents (bits (table{order} i)) (extension {n} (table{n} (parentAt k)) m.val)','']
    span_names=[]
    for block in blocks:
        start=block['first_parent'];count=block['parent_count'];name=f'span{start}'
        span_names.append(name)
        lines += [f'theorem {name} : RangeFor P {start} {count} := by',
            '  intro j m',f'  exact W868.NineCatalogue.Stage{order}Batch{start}.complete j m','']
    lines += [f'theorem completeRange : RangeFor P 0 {parent_count} :=',
        '  '+balanced_join(span_names),'',f'theorem steps (k : Fin {parent_count}) (m : Fin (2^{n})) :',
        f'    HasFour (extension {n} (table{n} k) m.val) ∨']
    if order==9:lines += [f'      ThreeColourable (extension {n} (table{n} k) m.val) ∨']
    lines += [f'      ∃ i, Represents (bits (table{order} i)) (extension {n} (table{n} k) m.val) := by',
        '  have equal : parentAt k.val = k := by',
        '    apply Fin.ext','    exact Nat.mod_eq_of_lt k.isLt',
        '  have result := fromRange completeRange k m','  rw [equal] at result',
        '  rcases result with four | three | represented','  · exact Or.inl four']
    if order==8:
        lines += ['  · cases three.1','  · exact Or.inr represented','',
            'theorem coverage : CoversFree 8 6431 table8 :=',
            '  advance_free seven_coverage steps']
    else:
        lines += ['  · exact Or.inr (Or.inl three.2)','  · exact Or.inr (Or.inr represented)','',
            'theorem coverage : CoversOrThree 9 14664 table9 :=',
            '  advance_terminal W868.NineCatalogue.Stage8Coverage.coverage steps']
    lines += ['',f'end {namespace}']
    imports=['NineCatalogueRanges','NineCatalogueData',
        'NineCatalogueSevenCoverage' if order==8 else 'NineCatalogueStage8Coverage',
        *(b['module'].split('.')[-1] for b in blocks)]
    return write_module(f'NineCatalogueStage{order}Coverage',imports,'\n'.join(lines),[namespace+'.coverage'])


def main():
    state=json.loads(STATE.read_text()) if STATE.exists() else {'completed':{},'blocks8':[],'blocks9':[],'batch_size':32}
    receipts=Receipts();log('started bounded-window catalogue campaign')
    receipts.wait_existing('W868Draft.NineCatalogueBoolean',WORKER/'r2/NineCatalogueBoolean.lean')
    receipts.wait_existing('W868Draft.NineCatalogueData',BASE/'critical-sat/nine-catalogue-lean/NineCatalogueData.lean')
    pilot=BASE/'critical-sat/nine-catalogue-batches/NineCatalogueStage9Batch0.lean'
    passed=receipts.ensure('W868Draft.NineCatalogueStage9Batch0',pilot)
    passed.update({'first_parent':0,'parent_count':16})
    if not state['blocks9']:state['blocks9']=[passed]
    state['completed'][passed['module']]=passed;save(state)
    # Existing helper release retains ownership of the filtering dependencies.
    receipts.ensure('W868Draft.NineCatalogueRanges',WORKER/'r2/NineCatalogueRanges.lean')
    seven_data=BASE/'critical-sat/seven-lean/SevenCatalogueData.lean'
    receipts.ensure('W868Draft.SevenCatalogueData',seven_data)
    lower=BASE/'critical-sat/lower-catalogue-batches'
    run_generator('lower_catalogue_batches.py',PACKET/'seven-colouring-family.json.gz',lower,'--batch-size',32)
    lower_manifest=json.loads((lower/'lower-catalogue-manifest.json').read_text())
    for spec in lower_manifest['sources']:
        completed=receipts.ensure(spec['module'],spec['source'])
        state['completed'][spec['module']]=completed;save(state)
    receipts.wait_existing('W868Draft.NineCatalogueSevenFilter',BASE/'critical-sat/nine-catalogue-lean/NineCatalogueSevenFilter.lean')
    seven=write_module('NineCatalogueSevenCoverage',['AllCatalogueCoverage7','NineCatalogueSevenFilter'],
        'namespace W868.NineCatalogue\n\ntheorem seven_coverage : CoversFree 7 685 table7 :=\n  filteredSevenCoverage coverageAll7\n\nend W868.NineCatalogue',
        ['W868.NineCatalogue.seven_coverage'])
    state['completed']['W868Draft.NineCatalogueSevenCoverage']=receipts.ensure('W868Draft.NineCatalogueSevenCoverage',seven);save(state)
    for order,total in [(8,685),(9,6431)]:
        blocks=state['blocks'+str(order)]
        start=sum(block['parent_count'] for block in blocks)
        while start<total:
            space_for_batch()
            size=min(state['batch_size'],total-start)
            output=CAMPAIGN/('stage'+str(order))
            run_generator('nine_catalogue_batches.py',PACKET,output,'--order',order,'--first',start,
                '--parents',size,'--batch-size',size,'--checker','full')
            manifest=json.loads((output/f'stage{order}-{start}-{size}-manifest.json').read_text())
            spec=manifest['sources'][0]
            completed=receipts.ensure(spec['module'],spec['source'])
            completed.update({'first_parent':start,'parent_count':size})
            blocks.append(completed);state['completed'][completed['module']]=completed;save(state)
            start+=size
        source=assembly(order,blocks);module=f'W868Draft.NineCatalogueStage{order}Coverage'
        state['completed'][module]=receipts.ensure(module,source);save(state)
        log('completed exact coverage through order '+str(order))
    state['coverage_complete']=True;save(state)
    log('full zero-through-nine catalogue coverage passed exact native kernel')


if __name__=='__main__':
    try:main()
    except Exception as error:
        log('campaign requires repair '+repr(error))
        raise
