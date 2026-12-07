'use strict';
const fs=require('node:fs');
const path=require('node:path');
const assert=require('node:assert/strict');
const crypto=require('node:crypto');
// Numerical predictor for the generic Apache-2.0 divisor-coverage checker by brandontomlin2.
// Original fork git SHA 994f22da26ff8949fd8ab884a9defdceecd88a3e. The eight-prime target allows every positive valuation at 3.
function runOdd(prefix,remaining,first,stop,limit=2000000,K=8192) {
  const B=10n**21n, sat=(x,y)=>x>y?x-y:0n;
  const sieve=new Uint8Array(65536); for(let i=2;i*i<sieve.length;i++) if(!sieve[i]) for(let j=i*i;j<sieve.length;j+=i)sieve[j]=1;
  let calls=0, leaves=0, reused=0, residue=0, firstBad=null;
  function gcd(a,b){while(b){const r=a%b;a=b;b=r}return a}
  function inverse(a,m){let s=1n,t=0n,b=m;while(b){const q=a/b;[a,b]=[b,a%b];[s,t]=[t,s-q*t]}return (s%m+m)%m}
  function cover(fs,u,s){const T=s-u;let ds=[1n];for(const [q,e] of fs){let init=ds.slice(),p=1n;for(let i=0;i<e;i++){p*=q;for(const a of init)ds.push(a*p)}}ds.sort((a,b)=>a<b?-1:a>b?1:0);
    let W=0n, bits=1n, i=0;while(i<ds.length&&ds[i]<u&&W+ds[i]<=K){W+=ds[i];bits|=bits<<ds[i];i++}const mask=(1n<<(W/2n+1n))-1n,miss=mask&~bits;let C=miss?BigInt(miss.toString(2).length):0n;if(C===0n||2n*C>T||C>u||2n*C>W)return null;
    let hi=W-C;while(hi<T/2n&&i<ds.length&&ds[i]<u&&C+ds[i]<=hi+1n){hi+=ds[i++]}
    if(hi<T/2n)return null;let G=1n,fold=bits;while(G<=64n){const m=(1n<<(sat(C+1n,G)))-1n;if((fold&m)===m)break;fold|=bits>>G;G++}
    const checkedWindowMask=(1n<<sat(C+1n,G))-1n;if((fold&checkedWindowMask)!==checkedWindowMask)return null;
    const centralMask=(1n<<(W-2n*C+1n))-1n;if(((bits>>C)&centralMask)!==centralMask)return null;
    let ns=[];for(let j=1n;j<C;j++)if(!((bits>>j)&1n))ns.push(j);return {C,G,ns};
  }
  function xs(u,s,P,r,c){const {C,G,ns}=c,T=s-u;if(u+2n*C>(P+1n)*T+1n)return false;let b=u,t=T,p=P;for(let k=r;k>=1;k--){if(b*(1n+sat(t+1n,2n*C)/G)**BigInt(k)<B)return false;b*=p;t*=p;p+=2n}
    const g=gcd(2n*u,s),needed=ns.filter(x=>x%g===0n);if(!needed.length)return true;const a=s/g, inv=inverse(2n*u/g%a,a);return needed.every(x=>u*((a-(x/g)%a)*inv%a)>=B);
  }
  function x1(u,s,P,c){const {C,G,ns}=c,d=2n*u-s,T=s-u,k=s/d,rho=s%d,qa=(2n*u-1n)/d,qb=(B-1n)/u;if((qa<qb?qa:qb)*G+2n*C>T+1n||u+2n*C>(P+1n)*T+1n)return false;
    for(const e of ns)if(e>=rho&&(e-rho)%d===0n&&k>=(e-rho)/d){const q=k-(e-rho)/d;if(q>=P&&q*u<B)return false}
    if(!rho||k+2n<=P)return true;const q=k+1n;let pw=q*q,sg=1n+q+pw;for(;u*pw<B;){if(ns.includes(sat(s*sg,2n*u*pw)))return false;pw*=q;sg+=pw}return true;
  }
  function times(P,r){let n=1n,d=1n;for(let i=0;i<r;i++,P+=2n){n*=P;d*=P-1n}return [n,d]}
  function rec(fs,u,s,r,P,c,cap=null){if(++calls>limit)throw Error('budget');if(s>=2n*u)return true;
    if(r===1){leaves++;if(s*P<=2n*u*(P-1n))return true;c=c||cover(fs,u,s);if(c&&(x1(u,s,P,c)||xs(u,s,P,1,c)))return true;firstBad=fs.map(([q,e])=>[Number(q),e]);return false}
    const lo=2n*((1n+s/(2n*u-s))/2n)+1n;if(P<lo)P=lo;let [tm,td]=times(P,r);if(u*tm>=B||s*tm<=2n*u*td)return true;if(!c)c=cover(fs,u,s);else reused++;if(!cap&&c&&xs(u,s,P,r,c)){residue++;return true}
    for(let q=P;q<(cap||B);q+=2n){if(q<65536n&&sieve[Number(q)])continue;const q2=q+2n;[tm,td]=times(q2,r-1);if(u*q*tm>=B||s*q*tm<=2n*u*(q-1n)*td)return true;
       const childCtx=c&&q*c.G+2n*c.C<=s-u+1n&&u+2n*c.C<=(q+1n)*(s-u)+1n?c:null;
       let v=u*q,sg=s*(q+1n);for(let e=1;v*tm<B;e++,v*=q,sg=sg*q+s){if(!rec([...fs,[q,e]],v,sg,r-1,q2,childCtx))return false}
    }return true;
  }
  let u=1n,s=1n;const fs=prefix.map(([q,e])=>[BigInt(q),e]);for(const [q,e] of fs){u*=q**BigInt(e);s*=(q**BigInt(e+1)-1n)/(q-1n)}
  let ok;try{ok=rec(fs,u,s,remaining,BigInt(first),null,stop?BigInt(stop):null)}catch(e){if(e.message!=='budget')throw e;ok=null}return {prefix,remaining,first,stop,ok,firstBad,calls,leaves,reused,residue}
}
// The last endpoint is 10^21, exactly representable here and converted to BigInt before testing.

function partitionRow(run, input, cap) {
  const B=10n**21n, top=Number(B), count={tests:0, speculativeNodes:0, leafNodes:0, maxLeaf:0, leaves:0, primeSplits:0, joins:0, nondeficient:0};
  function factors(fs){let u=1n,s=1n;for(const [p,e] of fs){const a=BigInt(p);u*=a**BigInt(e);s*=(a**BigInt(e+1)-1n)/(a-1n)}return [u,s]}
  function bound(fs,q,r){let v=factors(fs)[0], m=1n;for(let i=0;i<r;i++)m*=BigInt(q+2*i);return v*m}
  function cover(fs,r,p,z,K,known){
    const [u,s]=factors(fs);
    if(s>=2n*u){count.nondeficient++;return {kind:'nondeficient',fs,r,p,z}}
    let test=known;
    if(!test){test=run(fs,r,p,z,cap,K);count.tests++;count.speculativeNodes+=test.calls}
    if(test.ok&&test.calls<=cap){count.leaves++;count.leafNodes+=test.calls;count.maxLeaf=Math.max(count.maxLeaf,test.calls);return {kind:'leaf',fs,r,p,z,K,nodes:test.calls}}
    if(z-p>2){let mid;
      if(z===top){
        const fails=q=>{let tm=1n,td=1n;for(let j=0;j<r;j++){let v=BigInt(q+2*j);tm*=v;td*=v-1n}return u*tm>=B||s*tm<=2n*u*td};
        let hi=p+2,step=2;while(!fails(hi)){step*=2;hi=p+step;if(!Number.isSafeInteger(hi))throw Error('no finite size cutoff')}
        let lo=p;while(hi>lo+2){const center=lo+2*Math.floor((hi-lo)/4);if(fails(center))hi=center;else lo=center}mid=hi;
      } else {mid=p+2*Math.max(1,Math.floor((z-p)/4));}
      if(!(p<mid&&mid<z))throw Error('split endpoints '+JSON.stringify({p,z,mid}));
      const left=cover(fs,r,p,mid,K),right=cover(fs,r,mid,z,K);
      count.joins++;return {kind:'interval',mid,left,right}}
    if(r<=2)throw Error('single last prime range failed '+JSON.stringify({fs,r,p,z,K,test}));
    if(z!==p+2||p%2!==1)throw Error('single endpoint '+p+' '+z);
    const cases=[];const min=bound(fs,p+2,r-1);let v=min*BigInt(p);for(let e=1;v<B;e++,v*=BigInt(p)){
      cases.push(cover([...fs,[p,e]],r-1,p+2,top,K));}
    count.primeSplits++;return {kind:'prime',cases}
  }
  const a=input.row;
  const tree=cover(a.prefix,a.remaining,a.first,a.stop,input.K,a);
  return {tree,count};
}

function emitEight(source, adapter, input, forest) {
 const B=10n**21n,hi=Number(B),target='Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3';
 const ns='OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1';
 const fsIds=new Map(),prefixes=[],leafList=[],notes=[],groups=[],result=[];
 const N=n=>n===hi?'CaseBound':String(n),pair=(p,e)=>'('+p+','+e+')';
 function prefix(fs){const k=JSON.stringify(fs);if(!fs.length)return '([] : Coordinates)';if(fsIds.has(k))return fsIds.get(k);let s='P'+fsIds.size;
   fsIds.set(k,s);prefixes.push('abbrev '+s+' : Factors := ['+fs.map(([p,e])=>pair(p,e)).join(',')+']');return s;}
 function floorNum(fs){return fs.reduce((u,[p,e])=>u*BigInt(p)**BigInt(e),1n);}
 function cutoff(fs,q,r){let t=floorNum(fs);for(let i=0;i<r;i++)t*=BigInt(q+2+2*i);let e=1,v=t*BigInt(q);while(v<B){e++;v*=BigInt(q)}return e;}
 function shape(t,fs,r,p,z){
  if(t.kind==='leaf'||t.kind==='nondeficient'){
    if(JSON.stringify([t.fs,t.r,t.p,t.z])!==JSON.stringify([fs,r,p,z]))throw Error('leaf shape');
    if(t.kind==='nondeficient'){const s=fs.reduce((u,[p,e])=>u*((BigInt(p)**BigInt(e+1)-1n)/(BigInt(p)-1n)),1n);if(r<1||s<2n*floorNum(fs))throw Error('nondeficient');return 'fullAbundant (by decide) (by decide +kernel)'}
    if(!(r>=2&&r<=9&&t.nodes>0&&t.nodes<=16000))throw Error('unsupported leaf');leafList.push(t);prefix(fs);return t;
  }
  if(t.kind==='interval'){if(t.mid<=p||t.mid>=z)throw Error('interval');return {mid:t.mid,left:shape(t.left,fs,r,p,t.mid),right:shape(t.right,fs,r,t.mid,z)};}
  if(t.kind!=='prime'||p%2!==1||z!==p+2||t.cases.length+1!==cutoff(fs,p,r-1))throw Error('prime split');
  return {q:p,fs:prefix(fs),r:r-1,ee:t.cases.length+1,branches:t.cases.map((v,i)=>shape(v,[...fs,[p,i+1]],r-1,p+2,hi))};
 }
 const parsed=input.map(({row},i)=>shape(forest[i].tree,row.prefix,row.remaining,row.first,row.stop));
 const groupsByK=new Map();for(const a of leafList){let gr=groupsByK.get(a.K);if(!gr||gr.nodes+a.nodes>16000||gr.list.length>=20){gr={name:'G'+groups.length,table:'T'+groups.length,id:groups.length,K:a.K,nodes:0,list:[]};groups.push(gr);groupsByK.set(a.K,gr)}
   a.ref='useBlock '+gr.name+' '+gr.list.length;gr.list.push(a);gr.nodes+=a.nodes;}
 function render(t){if(typeof t==='string')return t;if(t.ref)return t.ref;
   if(t.mid!==undefined)return 'joinRanges '+t.mid+' ('+render(t.left)+') ('+render(t.right)+')';
   let e='endExponents (fs := '+t.fs+') (q := '+t.q+') (E := '+t.ee+') (P := '+(t.q+2)+') (r := '+t.r+') (by decide) (by decide +kernel)';
   for(let i=t.branches.length-1;i>=0;i--)e='countExponent ('+render(t.branches[i])+') ('+e+')';return 'primeRange (by decide) ('+e+')';}
 const records=new Map();const sk=(fs,p,z)=>JSON.stringify([fs,p,z]);
 input.forEach(({row:a},i)=>{const name='R'+i;const key=sk(a.prefix,a.first,a.stop);if(records.has(key))throw Error('duplicate');records.set(key,name);result.push('private theorem '+name+' : CaseRange '+prefix(a.prefix)+' '+a.first+' '+N(a.stop)+' '+a.remaining+' :=\n  '+render(parsed[i]));});
 const owned=new Set();function get(fs,p,z){const key=sk(fs,p,z),x=records.get(key);if(!x)throw Error('row missing '+key);owned.add(key);return x;}
 const roots=[];for(let e=1;e<=29;e++){const fs=[[3,e]],bounds=e===29?[5,hi]:[5,7,9,13,17,hi],columns=[];
  for(let j=0;j<bounds.length-1;j++){const p=bounds[j],z=bounds[j+1];if(records.has(sk(fs,p,z))){columns.push(get(fs,p,z));continue;}
   if(z!==p+2)throw Error('unexpected partition gap');const ce=cutoff(fs,p,6);let tail='endExponents (fs := '+prefix(fs)+') (q := '+p+') (E := '+ce+') (P := '+(p+2)+') (r := 6) (by decide) (by decide +kernel)';
   for(let k=ce-1;k>=1;k--)tail='countExponent ('+get([...fs,[p,k]],p+2,hi)+') ('+tail+')';columns.push('primeRange (by decide) ('+tail+')');}
  let proof=columns.pop();for(let j=columns.length-1;j>=0;j--)proof='joinRanges '+bounds[j+1]+' ('+columns[j]+') ('+proof+')';const name='E'+e;roots.push(name);result.push('private theorem '+name+' : CaseRange '+prefix(fs)+' 5 CaseBound 7 :=\n  '+proof);}
 if(owned.size!==input.length)throw Error('unused original rows '+owned.size+' '+input.length);
 let main='rangeClosed_exp_of_size (fs := []) (p := 3) (E := 30) (P := 5) (stop := CaseBound) (r := 7) (by decide) (by decide +kernel)';
 for(let j=roots.length-1;j>=0;j--)main='rangeClosed_exp_cons (fs := []) (p := 3) (E := '+(j+1)+') (P := 5) (stop := CaseBound) (r := 7) '+roots[j]+' ('+main+')';
 let first=source.slice(0,source.indexOf('theorem k10h2_of_root ')).replace(/^import OMAReductions\.[^\n]+/,'import OMAReductions.'+ns.slice(4)).replace(/theorem k10_root[\s\S]*$/,m=>m.replace('theorem k10_root','theorem eightRoot').replace('card = 10','card = 8').replace('21) 9)','21) 7)').replace('L.length = 9','L.length = 7'));
 first=first.replace(/\/-!\nTen prime factors, three divides n:[\s\S]*?-\/\n\ntheorem eightRoot/,'/-! Decode the eight-prime registered case. -/\n\ntheorem eightRoot');
 const oldStart=first.indexOf('theorem k7_apply2 '),oldEnd=first.indexOf('/-!\nWave 5:',oldStart);if(oldStart<0||oldEnd<oldStart||/^(?:namespace|section|end)\\b/m.test(first.slice(oldStart,oldEnd)))throw Error('unverified seven-only source section');first=first.slice(0,oldStart)+first.slice(oldEnd);
 const heads=groups.map(g=>'private abbrev '+g.table+' : List Block := ['+g.list.map(a=>'('+a.r+','+prefix(a.fs)+','+a.p+','+N(a.z)+')').join(',')+']\nprivate theorem '+g.name+' : BlocksClosed CaseBound '+g.table+' := blocksF9_sound (K := '+g.K+') (lg := 16) (by decide +kernel)');
 let out=first+adapter+'\nprivate theorem fullAbundant {fs : Coordinates} {p z r : ℕ} (hr : 0 < r)\n    (h : 2 * number fs ≤ divisorSum fs) : CaseRange fs p z r :=\n  rangeClosed_of_nodeClosed (nodeClosed_of_nondeficient hr h)\n\n'+[('private abbrev Factors := Coordinates\n'+prefixes.join('\n')),...heads,...result,'private theorem eightRoots : ∀ e, 0 < e → CaseRange [(3,e)] 5 CaseBound 7 :=\n  '+main].join('\n\n')+'\n\nend OddWeirdSubproblems\n\ntheorem OMA.solution : '+ns+'.H3 := by\n  intro n hn ho ha hprim h3 hc\n  apply OddWeirdSubproblems.eightRoot hn ho ha hprim hc h3\n  exact OddWeirdSubproblems.eightRoots _ (Nat.prime_three.factorization_pos_of_dvd ho.pos.ne\' h3)\n';
 const attribution='/-\nArithmetic engine adapted from brandontomlin2/open-math-agents, commit\n994f22da26ff8949fd8ab884a9defdceecd88a3e, under Apache-2.0.\nThe eight-prime partition, certificate assembly and registered adapter are new.\n-/\n';out=attribution+out;return {out,summary:{rows:input.length,leaves:leafList.length,groups:groups.length,prefixes:prefixes.length,nodes:leafList.reduce((n,x)=>n+x.nodes,0),max_leaf_nodes:Math.max(...leafList.map(x=>x.nodes)),max_group_nodes:Math.max(...groups.map(x=>x.nodes)),source_chars:out.length},target};
}
const inputPath=process.argv[2];
assert.ok(inputPath,'Pass the credited original ten-prime proof at the revision in EightPrimes.md.');
const original=fs.readFileSync(inputPath,'utf8');
assert.equal(crypto.createHash('sha256').update(original).digest('hex'),'f62118d0c0292889b12ccd56b273224f623d088dcd4bf7fd0bc06ea69636b677');
const rows=JSON.parse(fs.readFileSync(path.join(__dirname,'..','erdos-470-seven-eight-nine-primes','support-8.json'),'utf8')).rows;
const extra=runOdd([[3,29]],7,5,1e21,16000,8192);
assert.equal(extra.ok,true);
assert.equal(extra.calls,2);
rows.push({K:8192,row:extra});
const forest=rows.map(input=>partitionRow(runOdd,input,16000));
const compact=fs.readFileSync(path.join(__dirname,'CompactRange.lean.fragment'),'utf8');
const result=emitEight(original,compact,rows,forest);
const existing=fs.readFileSync(path.join(__dirname,'proofs','Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.lean'),'utf8');
assert.equal(result.out,existing);
console.log(JSON.stringify(result.summary));
