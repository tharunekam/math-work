import {capCoverCertificate} from './cap-extension-cover.mjs';
export function solveCapPackingWithCover(pools,fixed,forbiddenShort,settings){
const N=2187,perBit=Array.from({length:N},(_,i)=>1n<<BigInt(i)),plus=new Uint16Array(N*N),minus=new Uint16Array(N),rep=new Uint16Array(N);for(let x=0;x<N;x++)for(let y=0;y<N;y++)plus[x*N+y]=3*plus[(x/3|0)*N+(y/3|0)]+(x+y)%3;for(let x=0;x<N;x++){minus[x]=plus[x*N+x];rep[x]=Math.min(x,minus[x]);}const eq=[[38,85],[119,1310],[314,1260],[423,460],[870,884]],close=xs=>{const S=new Set(xs);for(const[a,b]of eq)if(S.has(a)||S.has(b)){S.add(a);S.add(b);}return [...S].sort((a,b)=>a-b);},mask=a=>a.reduce((v,x)=>v|perBit[x],0n),sec=(a,b)=>perBit[rep[plus[a*N+b]]]|perBit[rep[plus[a*N+minus[b]]]],pairMask=qs=>{let r=0n;for(let j=1;j<qs.length;j++)for(let i=0;i<j;i++)r|=sec(qs[i],qs[j]);return r;};const addGD=(x,y)=>plus[N*x+y],subGD=(x,y)=>plus[N*x+minus[y]];const domainPG=Array.from({length:N},(_,i)=>i).filter(i=>i&&rep[i]===i&&!forbiddenShort.includes(i)),allPG=mask(domainPG);const ids=new Map;function group(rows){const map=new Map;for(const m of rows){const k=m.space.join(',')+'/'+m.short.join(',');if(map.has(k)){map.get(k).signs.push(m.id);continue;}const Q=close(m.short),q={id:m.id,s:m.support,signs:[m.id],S:Q,short:mask(Q),B:pairMask(Q),H:mask(m.space),L:mask(m.cells.filter(x=>x[1]).map(x=>x[0]))};map.set(k,q);ids.set(q.s+':'+q.id,q);}return [...map.values()];}const cond=group(fixed),groups=pools.map(([i,ds])=>[i,group(ds)]);function rel(a,b){const d=a.H&b.H;if((d&(d-1n))!==0n||(d&(~a.short|~b.short))!==0n)return false;return !(a.short&(b.B|b.L))&&!(b.short&(a.B|a.L));}
function initial(){return {S:[1],M:perBit[1],B:0n,L:0n,H:[]};}function attach(st,m){if(st.M&m.B||m.short&(st.B|st.L|~allPG)||m.L&st.M||m.B&m.short||m.short&m.L||st.H.some(x=>!rel(x,m)))return null;let M=st.M,B=st.B|m.B;const S=st.S.slice();for(const q of m.S)if(!(M&perBit[q])){for(const v of S)B|=sec(q,v);M|=perBit[q];S.push(q);}if(B&M)return null;return {S,M,B,L:st.L|m.L,H:[...st.H,m]};}
let base=initial();for(const m of cond){base=attach(base,m);if(!base)throw Error('known fixed caps collide');}const capOK=(st,m)=>!(m.short&(st.B|st.L|~allPG))&&!(st.M&(m.B|m.L));function ordered(ds,st,newest){return ds.map(([i,rows])=>[i,rows.filter(m=>capOK(st,m)&&(!newest||rel(m,newest)))]).sort((a,b)=>a[1].length-b[1].length||a[0]-b[0]);}let root=ordered(groups.map(([i,r])=>[i,r.filter(m=>base.H.every(k=>rel(k,m)))]),base,null);
const requires=(rows,field)=>{let v=rows[0][field];for(let i=1;i<rows.length&&v;i++)v&=rows[i][field];return v;};
const baseCommon=new Map(root.filter(x=>x[1].length).map(([i,ds])=>[i,[requires(ds,'H'),requires(ds,'L')]]));
function infer(st,ds){
  for(let round=0;round<=ds.reduce((n,p)=>n+p[1].length,0)+2;round++){
    if(ds.some(p=>!p[1].length))return null;
    let requiredShort=st.M,requiredLong=st.L;const newPoints=new Set,restrictions=[];
    for(const [i,rows]of ds){
      const common=requires(rows,'short'),l=requires(rows,'L'),h=requires(rows,'H'),bg=baseCommon.get(i);
      requiredShort|=common;requiredLong|=l;
      for(const q of rows[0].S)if(common&perBit[q]&&!(st.M&perBit[q]))newPoints.add(q);
      if(!bg||bg[0]!==h||bg[1]!==l)restrictions.push([i,h,l]);
    }
    if(requiredShort&(st.B|requiredLong|~allPG))return null;
    let M=st.M,B=st.B,S=st.S.slice();
    for(const q of newPoints){for(const x of S)B|=sec(x,q);M|=perBit[q];S.push(q);}
    if(M&B||S.length>112)return null;
    const state={S,M,B,L:requiredLong,H:st.H};let changed=false;const next=[];
    for(const [i,ds0]of ds){const keep=[];for(const q of ds0){if(!capOK(state,q))continue;let yes=true;
      for(const [j,h,l]of restrictions)if(i!==j){let mask=q.H&h;if(mask&(mask-1n)||mask&(q.L|l)){yes=false;break;}}
      if(yes)keep.push(q);
    }if(!keep.length)return null;next.push([i,keep]);if(keep.length!==ds0.length)changed=true;}
    ds=next.sort((a,b)=>a[1].length-b[1].length||a[0]-b[0]);st=state;if(!changed)return [ds,st];
  }throw Error('finite domain inference failed to stabilize');
}

const min=root[0],branches=settings.branchIds?min[1].filter(r=>settings.branchIds.includes(r.id)):min[1];let best={ids:[],shorts:[]};const path=[];function count(x,lim){let n=0;while(x&&n<lim){x&=x-1n;n++;}return n;}const outcomes=[];
for(const first of branches){let work=0,nodes=0,cuts=0,coverCuts=0,unary=0,optimal=null,stopped=false,maxDepth=0;const freq=[];function remember(st){if(path.length>maxDepth)maxDepth=path.length;if(path.length>best.ids.length){best={ids:path.map(x=>[x.s,x.id]),shorts:st.S.slice(),uncovered:36-cond.length-path.length};}}function visit(ds,st){if(stopped||optimal)return;nodes++;if(ds.length){const closure=infer(st,ds);if(!closure){unary++;return;}[ds,st]=closure;}freq[path.length]=(freq[path.length]||0)+1;remember(st);if(!ds.length){optimal={choices:path.map(x=>[x.s,x.id]),shorts:st.S};return;}if(path.length>=4&&(st.S.length>112||count(allPG&~(st.B|st.L),112)<112)){cuts++;return;}if(capCoverCertificate(N,addGD,subGD,rep,st.S,allPG&~(st.B|st.L|st.M),112).excluded){coverCuts++;return;}const [_,D]=ds[0],others=ds.slice(1);if(!D.length){unary++;return;}for(const row of D){if(++work>settings.budget){stopped=true;return;}const next=attach(st,row);if(!next)continue;const d=ordered(others,next,row);if(d.length&&!d[0][1].length){unary++;continue;}path.push(row);visit(d,next);path.pop();if(stopped||optimal)return;}}const S=attach(base,first);if(S){const dis=ordered(root.slice(1),S,first);path.push(first);visit(dis,S);path.pop();}outcomes.push({first:[first.s,first.id],original_signed_ids:first.signs,work,nodes,maximum_additional_hosts:maxDepth,empty_supports:unary,upper_cap_bound:cuts,disjoint_cap_cover_cuts:coverCuts,frequencies:freq,mandatory_short_long_propagation:true,exhausted:!stopped&&!optimal,witness:optimal});if(optimal)break;}return {compulsory_geometry_support:min[0],total_inequivalent_root_geometries:min[1].length,root_domains:root.map(([i,r])=>[i,r.length]),outcomes,best};
}
