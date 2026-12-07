function explainChoices(n,input,assumptions,getChoice,limit=100000){
 const clauses=input.concat(assumptions.map(t=>[t])).map(r=>Int32Array.from(r)),watch=Array.from({length:2*n+2},()=>[]),value=new Int8Array(n+1),lev=new Int32Array(n+1),why=new Int32Array(n+1).fill(-1);
 const trail=[],levels=[],idx=l=>2*Math.abs(l)+(l<0?1:0),val=l=>value[Math.abs(l)]*(l<0?-1:1);let head=0,conflicts=0,decisions=0,restarts=0;
 function enqueue(l,reason){const v=Math.abs(l),s=l>0?1:-1;if(value[v])return value[v]===s;value[v]=s;lev[v]=levels.length;why[v]=reason;trail.push(l);return true}
 function attach(k){const c=clauses[k];if(c.length>=2){watch[idx(c[0])].push(k);watch[idx(c[1])].push(k)}}
 for(let k=0;k<clauses.length;k++){const c=clauses[k];if(!c.length)return{unsat:true,conflicts:0,proof:[[]]};if(c.length===1&&!enqueue(c[0],k))return{unsat:true,conflicts:0,proof:[[]]};attach(k)} 
 function prop(){while(head<trail.length){const bad=-trail[head++],W=watch[idx(bad)];let i=0,j=0;while(i<W.length){const k=W[i++],c=clauses[k];if(c[0]===bad){c[0]=c[1];c[1]=bad}if(c[1]!==bad)throw Error('bad watch');const a=c[0];if(val(a)>0){W[j++]=k;continue}let h=2;while(h<c.length&&val(c[h])<0)h++;if(h<c.length){const u=c[h];c[h]=bad;c[1]=u;watch[idx(u)].push(k);continue}W[j++]=k;if(val(a)<0||!enqueue(a,k)){while(i<W.length)W[j++]=W[i++];W.length=j;return k}}W.length=j}return -1}
 function back(to){if(levels.length<=to)return;const cut=levels[to];while(trail.length>cut){const v=Math.abs(trail.pop());value[v]=0;why[v]=-1;lev[v]=0}levels.length=to;head=trail.length}
 const events=[];
 function explainAt(conflict,target){
   const wanted=new Set(target), have=new Set(clauses[conflict]),parents=[conflict];
   for(let i=trail.length-1;i>=0;i--){
     const lit=trail[i];
     if(wanted.has(-lit) || !have.has(-lit))continue;
     const k=why[Math.abs(lit)];
     if(k<0)throw Error('Unexplained decision literal');
     const reason=clauses[k];if(!reason.includes(lit))throw Error('Bad reason');
     parents.push(k);have.delete(-lit);
     for(const x of reason)if(x!==lit){if(have.has(-x))throw Error('Tautology in conflict explanation');have.add(x)}
   }
   if([...have].some(x=>!wanted.has(x)))throw Error('Wrong first-UIP explanation');
   events.push([parents,target.filter(x=>!have.has(x))]);
 }
 const proof=[],seen=new Uint8Array(n+1);let since=0,next=72;
 for(;;){const contradiction=prop();if(contradiction>=0){conflicts++;since++;if(!levels.length){explainAt(contradiction,[]);proof.push([]);return{unsat:true,conflicts,decisions,restarts,proof,events}}
 let count=0,k=contradiction,u=0,i=trail.length-1;const L=[0],touched=[];
 do{if(k<0)throw Error('missing implication');for(const l of clauses[k]){const v=Math.abs(l);if(v===Math.abs(u)||seen[v]||lev[v]===0)continue;seen[v]=1;touched.push(v);if(lev[v]===levels.length)count++;else L.push(l)}while(!seen[Math.abs(trail[i])]){if(--i<0)throw Error('no pivot')}u=trail[i--];seen[Math.abs(u)]=0;count--;k=why[Math.abs(u)]}while(count>0);
 L[0]=-u;for(const v of touched)seen[v]=0;let jump=0,p=1;for(let j=1;j<L.length;j++)if(lev[Math.abs(L[j])]>jump){jump=lev[Math.abs(L[j])];p=j}if(p>1)[L[1],L[p]]=[L[p],L[1]];
 explainAt(contradiction,L);back(jump);const pos=clauses.length;clauses.push(Int32Array.from(L));attach(pos);if(!enqueue(L[0],pos))throw Error('assertion');proof.push(L);

 if(conflicts>=limit)return{unsat:null,conflicts,decisions,restarts,learned:proof.length};
 if(since>=next){back(0);since=0;restarts++;next=64+((restarts&-restarts)*32)}continue}

 const nextChoice=getChoice();
 if(!Number.isInteger(nextChoice)||!nextChoice||Math.abs(nextChoice)>n||value[Math.abs(nextChoice)])throw Error('Invalid or missing decision');
 levels.push(trail.length);decisions++;enqueue(nextChoice,-1)
 }
}

export {explainChoices};
