import {createHash} from 'node:crypto';
import {writeFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {coordinates} from './enumerate-vector-host-signs.mjs';
export function literalSpecimen323(){const A=coordinates(),c={"rows":["010000","000010","211222","001000","100000","011111","000000","000100","000001"],"phases":[2,2,0,2,0,1,0,0,1],"triples":["018","238","458","678","027","147","367","587","034","154","274","684","046","136","286","576","053","123","463","783","065","185","245","375","071","261","351","481","082","172","342","562","160","250","380","470"]},B=[0,11,243,322,416,892,901,1781,2022],first=[0,1,2,3,4,5,9,10,11,27,28,29,81,82,83,243,244,245,363,364,365,729,730,731,1860,1861,1862],orig=new Map([[1,0]]);const num=(i,o)=>3*parseInt(c.rows[i],3)+(c.phases[i]+o)%3;for(const t of c.triples){const [a,b,e]=[num(+t[0],0),num(+t[1],0),num(+t[2],1)],z=A.plus(a,A.plus(b,e));for(const [x,y] of [[a,b],[b,e],[e,a]])orig.set(A.axis(x,y),z);}if(orig.size!==109)throw Error('coordinate reconstruction');const models=[85,382,383,456,458,481].map(d=>({period:d,points:[...new Set(B.flatMap(x=>[x,A.plus(x,d),A.minus(x,d)]))].sort((a,b)=>a-b)}));if(models.some(m=>m.points.length!==27))throw Error('period cosets');return {A,c,orig,B,first,models};}
export function geometricVectorRosters(A,first,models,initial) {
  const n=2187,{plus,minus,neg,rep,axis}=A;
  function view(points,period){
    const columns=[],visited=new Set(),column=new Int8Array(n).fill(-1);
    for(const x of points)if(!visited.has(x)){
      const i=columns.length;columns.push(x);for(const q of [x,plus(x,period),minus(x,period)]){visited.add(q);column[q]=i;}
    }
    if(columns.length!==9||visited.size!==27)throw Error('wrong periodic set');
    const edge=new Int8Array(n).fill(-1),other=new Int8Array(n).fill(-1),xs=new Int16Array(n),ys=new Int16Array(n);
    for(let i=1;i<points.length;i++)for(let j=0;j<i;j++){
      const x=points[i],y=points[j],d=axis(x,y);if(d===period)continue;
      const a=Math.min(column[x],column[y]),b=Math.max(column[x],column[y]);if(a===b)throw Error('misidentified period');
      if(edge[d]>=0&&(edge[d]!==a||other[d]!==b))throw Error('ambiguous quotient pair');
      edge[d]=a;other[d]=b;xs[d]=x;ys[d]=y;
    }
    return {points,period,edge,other,xs,ys};
  }
  const views=[view(first,1),...models.map(m=>view(m.points,m.period))],mem=new Int32Array(n),space=new Int16Array(13),pows=[1,3,9,27,81,243,729],degree=new Int8Array(9);
  let spaces=0;const hist=views.map(()=>({compatible_geometry:0,with_long_intersections:0,compatible_bare_signs:0,model_cells:new Set(),operative_hull_pairs:0,hosts:[]}));
  function compatible(v){
    let edges=0;degree.fill(0);
    for(const d of space)if(v.edge[d]>=0){
      if(mem[v.period]===spaces)return -1;
      if(++degree[v.edge[d]]>2||++degree[v.other[d]]>2)return -1;
      edges++;
    }
    if(edges&&!degree.every(x=>x!==1))return -1;
    return edges;
  }
  function localSigns(v) {
    const out=[];
    for(const d of space){if(d===v.period){out.push([d,0]);continue;}if(v.edge[d]<0)continue;
      const x=v.xs[d],y=v.ys[d];let z=-1;
      for(const a of v.points)if(a!==x&&a!==y&&mem[axis(x,a)]===spaces){if(z!==-1)throw Error('four in coset');z=a;}
      if(z===-1)throw Error('missing third');
      const t=plus(plus(x,y),z);if(initial.has(d)&&initial.get(d)!==t)return null;
      out.push([d,t]);
    }
    return out;
  }
  function makeHostFilter(){
    const forced=new Map(),nshort=new Set();
    for(const [d,t] of initial)if(t){const axes=[...new Set([d,rep[plus(d,t)],rep[minus(d,t)],rep[t]])];for(const v of axes){forced.set(v,axes);nshort.add(v);}}
    function locallySupports(mandatory,local,period){
      const prescribed=new Map(mandatory);for(const [d,t] of local){if(prescribed.has(d)&&prescribed.get(d)!==t)return false;prescribed.set(d,t);}
      if(mem[period]===spaces){if(prescribed.has(period)&&prescribed.get(period)!==0)return false;prescribed.set(period,0);}
      for(const x of space){const U=forced.get(x);if(U&&U.some(y=>mem[y]!==spaces))return false;}
      const [d,t]=[...prescribed].find(([,s])=>s!==0)||[];if(t===undefined)return false;
      const h=rep[t],base=[d,rep[plus(d,t)],rep[minus(d,t)]],U=new Set([...base,h]),outer=Array.from(space).filter(x=>!U.has(x));
      if(U.size!==4||outer.length!==9)throw Error('bad affine support');
      for(const v of base)for(const a of outer){
        const two=[h,rep[plus(h,a)],rep[minus(h,a)]],three=[a,rep[plus(a,v)],rep[minus(a,v)]],long=new Set([...base,...two,...three]);
        if(long.size!==9)throw Error('nonquadrangular template');
        const short=Array.from(space).filter(x=>!long.has(x));
        if(short.some(x=>nshort.has(x)||prescribed.has(x)&&prescribed.get(x)!==0))continue;
        const cap=new Set([1,period,...short]);let ok=true;
        for(const x of cap)for(const y of cap)if(x<y&&(cap.has(rep[plus(x,y)])||cap.has(rep[minus(x,y)])))ok=false;
        if(!ok||base.some(x=>prescribed.has(x)&&prescribed.get(x)!==t))continue;
        for(const w of [a,neg[a]])if(two.every(x=>!prescribed.has(x)||prescribed.get(x)===w))
          for(const z of [v,neg[v]])if(three.every(x=>!prescribed.has(x)||prescribed.get(x)===z))return true;
      }
      return false;
    }
    return locallySupports;
  }
  const admits=makeHostFilter();
  function test(a,b,c){
    spaces++;let pos=0;for(const x of [0,b,neg[b]])for(const y of [0,c,neg[c]])space[pos++]=rep[plus(a,plus(x,y))];
    for(const y of [0,c,neg[c]])space[pos++]=rep[plus(b,y)];space[pos++]=rep[c];for(const d of space)mem[d]=spaces;
    const v0=views[0],n0=compatible(v0);if(n0<0)return;hist[0].compatible_geometry++;
    const mandatory=localSigns(v0);if(!mandatory)return;const fixed=new Map(mandatory);
    for(let i=1;i<views.length;i++){
      const v=views[i],h=hist[i],edges=compatible(v);if(edges<0)continue;h.compatible_geometry++;
      if(!edges&&!n0)continue;if(edges)h.with_long_intersections++;
      const f=localSigns(v);if(!f||f.some(([d,t])=>fixed.has(d)&&fixed.get(d)!==t))continue;
      h.compatible_bare_signs++;if(!admits(mandatory,f,v.period))continue;h.feasible_signed_templates=(h.feasible_signed_templates||0)+1;h.operative_hull_pairs+=edges;
      const orbs=new Set();for(const [d,t] of [...mandatory,...f])if(t)orbs.add(2187*Math.min(d,rep[plus(d,t)],rep[minus(d,t)])+t);
      h.hosts.push([Array.from(space).sort((a,b)=>a-b),[...orbs].sort((a,b)=>a-b)]);
      for(const [d,t] of f)if(t)h.model_cells.add(d*n+t);
    }
  }
  function enumerate(piv){
    const rows=piv.map(i=>pows[i]),free=[];
    for(let r=0;r<3;r++)for(let j=piv[r]+1;j<7;j++)if(!piv.includes(j))free.push([r,pows[j]]);
    function step(k){if(k===free.length){test(...rows);return;}const [i,x]=free[k];step(k+1);rows[i]+=x;step(k+1);rows[i]+=x;step(k+1);rows[i]-=2*x;}
    step(0);
  }
  for(let a=0;a<5;a++)for(let b=a+1;b<6;b++)for(let c=b+1;c<7;c++)enumerate([a,b,c]);
  return {total_spaces:spaces,rosters:hist.map((r,i)=>({...r,period:views[i].period,model_cells:[...r.model_cells].sort((a,b)=>a-b)}))};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const [period,output]=process.argv.slice(2),e=literalSpecimen323(),model=e.models.find(m=>m.period===Number(period));
 if(!model||!output)throw Error('Expected PERIOD OUTPUT');
 const z=geometricVectorRosters(e.A,e.first,[model],e.orig),r=z.rosters[1];
 if(z.total_spaces!==925771)throw Error('RREF enumeration incomplete');
 const hash=x=>createHash('sha256').update(JSON.stringify(x)).digest('hex');
 writeFileSync(output,JSON.stringify({sample:323,total_vector_subspaces:z.total_spaces,period:r.period,local_points:model.points,bare_signed_directions:e.orig.size,geometry_compatible:r.compatible_geometry,positive_anchored_vector_spaces:r.hosts.length,signed_cells:r.model_cells,all_host_sha256:hash(r.hosts),hosts:r.hosts})+'\n');
}
