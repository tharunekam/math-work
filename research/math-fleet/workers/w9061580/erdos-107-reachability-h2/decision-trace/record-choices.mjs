function recordChoices(n,input,assumptions,onChoice,limit=250000,seed=7){
 const clauses=input.concat(assumptions.map(t=>[t])).map(r=>Int32Array.from(r)),watch=Array.from({length:2*n+2},()=>[]),value=new Int8Array(n+1),lev=new Int32Array(n+1),why=new Int32Array(n+1).fill(-1),phase=new Int8Array(n+1),score=new Float64Array(n+1);
 const trail=[],levels=[],idx=l=>2*Math.abs(l)+(l<0?1:0),val=l=>value[Math.abs(l)]*(l<0?-1:1);let head=0,inc=1,conflicts=0,decisions=0,restarts=0;
 function enqueue(l,reason){const v=Math.abs(l),s=l>0?1:-1;if(value[v])return value[v]===s;value[v]=s;phase[v]=s;lev[v]=levels.length;why[v]=reason;trail.push(l);return true}
 function attach(k){const c=clauses[k];if(c.length>=2){watch[idx(c[0])].push(k);watch[idx(c[1])].push(k)}}
 for(let k=0;k<clauses.length;k++){const c=clauses[k];if(!c.length)return{unsat:true,conflicts:0,proof:[[]]};for(const l of c)score[Math.abs(l)]+=1/(c.length*c.length);if(c.length===1&&!enqueue(c[0],k))return{unsat:true,conflicts:0,proof:[[]]};attach(k)} 
 function prop(){while(head<trail.length){const bad=-trail[head++],W=watch[idx(bad)];let i=0,j=0;while(i<W.length){const k=W[i++],c=clauses[k];if(c[0]===bad){c[0]=c[1];c[1]=bad}if(c[1]!==bad)throw Error('bad watch');const a=c[0];if(val(a)>0){W[j++]=k;continue}let h=2;while(h<c.length&&val(c[h])<0)h++;if(h<c.length){const u=c[h];c[h]=bad;c[1]=u;watch[idx(u)].push(k);continue}W[j++]=k;if(val(a)<0||!enqueue(a,k)){while(i<W.length)W[j++]=W[i++];W.length=j;return k}}W.length=j}return -1}
 function back(to){if(levels.length<=to)return;const cut=levels[to];while(trail.length>cut){const v=Math.abs(trail.pop());value[v]=0;why[v]=-1;lev[v]=0}levels.length=to;head=trail.length}
 const proof=[],seen=new Uint8Array(n+1);let since=0,next=72;
 for(;;){const contradiction=prop();if(contradiction>=0){conflicts++;since++;if(!levels.length){proof.push([]);return{unsat:true,conflicts,decisions,restarts,proof}}
 let count=0,k=contradiction,u=0,i=trail.length-1;const L=[0],touched=[];
 do{if(k<0)throw Error('missing implication');for(const l of clauses[k]){const v=Math.abs(l);if(v===Math.abs(u)||seen[v]||lev[v]===0)continue;seen[v]=1;touched.push(v);score[v]+=inc;if(lev[v]===levels.length)count++;else L.push(l)}while(!seen[Math.abs(trail[i])]){if(--i<0)throw Error('no pivot')}u=trail[i--];seen[Math.abs(u)]=0;count--;k=why[Math.abs(u)]}while(count>0);
 L[0]=-u;for(const v of touched)seen[v]=0;let jump=0,p=1;for(let j=1;j<L.length;j++)if(lev[Math.abs(L[j])]>jump){jump=lev[Math.abs(L[j])];p=j}if(p>1)[L[1],L[p]]=[L[p],L[1]];
 back(jump);const pos=clauses.length;clauses.push(Int32Array.from(L));attach(pos);if(!enqueue(L[0],pos))throw Error('assertion');proof.push(L);
 inc*=1.045;if(inc>1e95){for(let j=1;j<=n;j++)score[j]*=1e-95;inc*=1e-95}
 if(conflicts>=limit)return{unsat:null,conflicts,decisions,restarts,learned:proof.length};
 if(since>=next){back(0);since=0;restarts++;next=64+((restarts&-restarts)*32)}continue}
 let best=0,hi=-1;for(let i=1;i<=n;i++)if(!value[i]&&score[i]>hi){best=i;hi=score[i]}if(!best)return{unsat:false,conflicts,decisions,assignment:[...value]};
 levels.push(trail.length);decisions++;seed=(Math.imul(seed,1664525)+1013904223)>>>0;const s=phase[best]||(seed&256?1:-1);onChoice(best*s);enqueue(best*s,-1)
 }
}

export {recordChoices};
