"use strict";
function verifyOrder(n, A, code, saved, options={}) {
 const {initial,prices}=code.engine;
 const full=options.fullInputs!==false, same=(x,y,k)=>{if(JSON.stringify(x)!==JSON.stringify(y))throw Error('replay mismatch: '+k);};
 if(![53,54,55,56,57].includes(n))throw Error('unknown order');
 const d=full?initial(n,A):saved.calibrated, p=full?prices(n,A):saved.priced;
 const cal=code.engine.moduleOf(A.low['calibrate-scale.js']),nom=cal.profile(n);cal.certifyScale(nom);
 const F=1000001n,G=1000000n,U=1000000000n,mx=nom.reduce((a,b)=>a>b?a:b),edge=nom[0],sch=d.data['inputs-58-60.json']['tensor-band-schur'].rows.find(v=>v.order===n);
 if(mx*F*1000n>=2544n*U*G||edge*F*1000n>=1104n*U*G||2n*(mx*F*F-edge*G*G)*1000n>=2917n*U*F*G||sch.signedMillionths>25550000)throw Error('reflected kernel uniform constants');
 if(full&&saved.calibrated)same(d,saved.calibrated,'geometry');if(full&&saved.priced)same(p,saved.priced,'signed and reflected prices');
 let rawData={...A.previous};A={...A,previous:rawData,reprice:full};
 const local=code.local.localTools(n,A,d,code.engine),N=Math.ceil((n===57?170:.054*n*n)/2)*2;
 const coarseEnd=({53:42,54:48,55:54,56:62,57:68})[n];
 const coarse=local.coarse(2,coarseEnd);
 if(coarse.length!==coarseEnd/2||coarse.some((r,j)=>r[0]!==n||r[1]!==2*j+2||r[2]<=0))throw Error('low energy coverage');
 const ledger=coarse.map(r=>[r[1],'local cofactor',r[2]]),next=n===53?54:n===54?58:coarseEnd;
 if(n<=54)for(let L=coarseEnd+2;L<=next;L+=2){const row=local.priced(L,n===53&&L===54,n===53&&L>=52,p.gram);if(row.failures.length||!row.audit.length||Math.min(...row.audit.map(x=>x[5]))<=0)throw Error('near-cofactor lower '+L);ledger.push([L,'priced local',Math.min(...row.audit.map(x=>x[5]))]);}
 const plain=code.solver.factory(n,A,d,p,code.engine),center=code.solver.factory(n,{...A,centralRescue:true},d,p,code.engine);
 const cutoff=({53:74,54:72,55:88,56:92,57:92})[n];let graph=null;
 for(let L=next+2;L<N;L+=2){
  const m=(n>=55||(n===53&&L===140))?center:plain;let row,raw;
  if(L<=cutoff){
   row=m.local(L);
   if(n===55&&full){const K=code.engine.assemble(n,A,d),R=K.runtime({sources:K.std,data:K.data});R.call('prepare-small-order',n);same(R.call('local-failure-thresholds',n,L),row,'fresh local-cut input '+L);}
   if(n<=54&&full){const calc=local.priced(L,false,n===53?L<=62:L===62,p.gram);same(calc.spec,row.spec,'historical local scale specification '+L);row=calc;}
   if(!row.failures.length){ledger.push([L,'local cofactor']);continue;}
   if(n===53&&56<=L&&L<=70&&L!==60){
    const cuts=m.thresholds(L,row),oldCuts=JSON.parse(A.previous['first-53-data/cuts-'+L+'.json']).filter(x=>!x[6]);
    let pos=Math.min(...row.failures.map(x=>x.rawMinimum));for(const c of cuts){if(c[0]!==pos||c[1]<=c[0])throw Error('threshold interval '+L);pos=c[1];}if(pos!==617928)throw Error('threshold endpoint '+L);
    const inc=cuts.filter(x=>!x[6]).map(([a,b,g,h,x,y])=>oldCuts.findIndex(([c,d,i,j,f,z])=>a>=c&&b<=d&&g<=i&&h<=j&&x<=f&&y<=z));if(inc.some(j=>j<0))throw Error('threshold containment '+L);
    if(inc.length){if(L!==58)throw Error('unexpected nonempty old graph');graph=code.graph.replay53(A,d,code.engine,code.graphInputs,L);}
    ledger.push([L,'threshold containment',inc.length]);continue;
   }
   raw=Math.min(...row.failures.map(x=>x.rawMinimum));
  }else raw=0;
  const r=m.direct(L,raw,true);if(r.n!==n||r.L!==L||r.loRaw!==raw||r.missing.length||!r.cells.length||BigInt(r.lower)*100000n<=BigInt(r.goal))throw Error('strict exact-energy interval '+n+'/'+L+' '+r.lower);ledger.push([L,'verified cells',r.lower,r.cells.length]);
 }
 if(ledger.length!==N/2-1||ledger.some((r,j)=>r[0]!==2*j+2))throw Error('finite lattice gap');
 const stat=code.continuation.continuation(n,A,d,code.engine,code.staticOverlays);
 if(n===57){if(stat.terminal.interval[0]!=='170/3249'||N!==170)throw Error('odd terminal');}
 else if(N*1000<54*n*n)throw Error('continuous join');
 return {n,ledger,graph,capacity:stat.capacity.staticFrom,reflected:stat.reflected.interval,terminal:stat.terminal?.interval||null};
}
module.exports={verifyOrder};