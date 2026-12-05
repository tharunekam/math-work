// Exhaustive local checks for the nonconstant labels in FourDensityBoundary.md.
// Labels are multisets up to permutation of exterior vertices. Terminal tests
// inspect only physical faces forced by the chosen cover of each asymmetric pair.
const size = x => { let n=0; for (;x;x&=x-1) ++n; return n; };
const bits = x => { const a=[]; for (;x;x&=x-1) a.push(x&-x); return a; };
const choices = (n,k) => Array.from({length:1<<n},(_,i)=>i).filter(x=>size(x)===k);
function verify(h,n=5) {
  const p=n-1,T=(1<<n)-1,A=7,K=T^A,k=h+1;
  const edges=choices(n,2), triples=choices(n,3), all=choices(n+h,p-1);
  const eligible=edges.reduce((m,e,i)=>m|((e&A)===e?1<<i:0),0);
  const profiles=[];
  function* labelMasks(start,left,mask){ if(!left){yield mask;return;} for(let i=start;i<=edges.length-left;++i) yield* labelMasks(i+1,left-1,mask|(1<<i)); }
  for(const L of [2,3,4].flatMap(d=>[...labelMasks(0,d,0)])) {
    const es=edges.filter((e,i)=>(L>>i)&1),d=es.length;
    if(d<2||d>4) continue;
    const deg=Array.from({length:n},(_,i)=>es.filter(e=>e&(1<<i)).length);
    if(deg.some((v,i)=>i<3?v===0:v===1)) continue;
    profiles.push({L,d,es});
  }
  const pairMasks=triples.map(t=>edges.reduce((m,e,i)=>m|((e&t)===e?1<<i:0),0));
  const proofCounts={core:0,starObstruction:0,unresolved:0}, bad=[];
  let multisets=0,covered=0;
  function patterns(set,mult) {
    const F=set.flatMap((a,i)=>Array(mult[i]).fill(a)),numTypes=set.length;
    if(F.length!==h||numTypes<2||!set.some(x=>x.d>=3)) return;
    if((set.reduce((a,x)=>a&x.L,eligible))!==0) return;
    const groups=[],faces=new Set(bits(A).map(i=>T^i));
    for(let v=0;v<h;++v) {
      for(const e of F[v].es) faces.add((T^e)|(1<<(n+v)));
      for(let w=0;w<v;++w) {
        const D=F[v].L^F[w].L;if(!D) continue;
        const options=[];
        for(let i=0;i<triples.length;++i){
          const c=D&pairMasks[i]; if(!c)continue;
          if(c===D) { options.push([i]);continue; }
          for(let j=i+1;j<triples.length;++j){
            const d=D&pairMasks[j];
            if(d!==D&&(c|d)===D) options.push([i,j]);
          }
        }
        if(!options.length)return;
        groups.push({v,w,options});
      }
    }
    const cap=4*k-2;
    if(faces.size+groups.reduce((v,g)=>v+Math.min(...g.options.map(x=>x.length)),0)>cap)return;
    ++multisets;
    const after=Array(groups.length+1).fill(0);
    for(let i=groups.length-1;i>=0;--i)after[i]=after[i+1]+Math.min(...groups[i].options.map(x=>x.length));
    function terminal(){
      ++covered;
      const spare=cap-faces.size;
      if([...faces].filter(f=>(f&K)!==K).length+spare<k){++proofCounts.core;return;}
      const unavailable=new Map();
      for(const s of all){
        const holes=bits(((1<<(n+h))-1)^s).map(z=>z|s).filter(f=>!faces.has(f));
        if(holes.length===0){++proofCounts.starObstruction;return;}
        if(holes.length===1){
          const f=holes[0];
          if(unavailable.has(f)){++proofCounts.starObstruction;return;}
          unavailable.set(f,s);
        }
      }
      ++proofCounts.unresolved;
      if(bad.length<3)bad.push({types:set.map(x=>x.es),mult,faces:[...faces]});
    }
    function visit(i){
      if(faces.size+after[i]>cap)return;
      if(i===groups.length){terminal();return;}
      const {v,w,options}=groups[i], ext=(1<<(n+v))|(1<<(n+w));
      for(const opt of options){
        if(faces.size+opt.length+after[i+1]>cap)continue;
        const add=opt.map(y=>(T^triples[y])|ext);
        for(const f of add)faces.add(f);
        visit(i+1);
        for(const f of add)faces.delete(f);
      }
    }
    visit(0);
  }
  function pick(set,mult,start,left,spend,unlike){
    if(!left){patterns(set,mult);return;}
    if(set.length>=4)return;
    // New groups contribute all cross pairs with members already chosen.
    for(let i=start;i<profiles.length;++i){
      const z=profiles[i];
      for(let c=1;c<=left;++c){
        const extra=spend+(z.d-2)*c, cross=unlike+c*(h-left);
        if(3+2*h+extra+cross+(left-c)*(h-left+c)>4*k-2)continue;
        pick([...set,z],[...mult,c],i+1,left-c,extra,cross);
      }
    }
  }
  pick([],[],0,h,0,0);
  return {h,p,m:n+h,k,multisets,covered,proofCounts,bad};
}
const data=[4,5,6,7].flatMap(n=>[3,4,5,6,7].map(h=>verify(h,n)));
if(data.some(r=>r.bad.length))throw Error(JSON.stringify(data.filter(r=>r.bad.length)));
console.log(JSON.stringify(data,null,2));
