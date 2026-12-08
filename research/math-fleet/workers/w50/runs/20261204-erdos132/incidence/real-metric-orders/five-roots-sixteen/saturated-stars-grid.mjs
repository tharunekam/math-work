function checkStars(D,maxDepth){
 const D2=D*D, ds=(p,q)=>(p[0]-q[0])**2+(p[1]-q[1])**2;
 const L=[0,0],R=[D,0], key=p=>p.join(',');
 const hi=[],lo=[];
 for(let x=1;x<D;x++)for(let y=1;y<D;y++){const p=[x,y];if(ds(p,L)<=D2&&ds(p,R)<=D2){hi.push(p);lo.push([x,-y]);}}
 const segs=[];
 for(const a of hi)for(const b of lo)if(ds(a,b)===D2)segs.push([a,b]);
 const cp=segs.map(()=>[]);for(let i=0;i<segs.length;i++)for(let j=i+1;j<segs.length;j++){
 const A=segs[i],B=segs[j];
 if(A.every(p=>B.every(q=>key(p)!==key(q)&&ds(p,q)<=D2)))cp[i].push(j);
 }
 const result={D,maxDepth,segments:segs.length,stars:'0',rows:{},best:null};
 let total=0;
 const east=(a,b)=>a[0]-b[0];const value=(p,q)=>ds(p,q);
 function walk(ids,opts){if(ids.length){const k=ids.length, S=ids.map(i=>segs[i]),U=S.map(s=>s[0]).sort(east),V=S.map(s=>[D-s[1][0],-s[1][1]]).sort(east);
 const pal=[...new Set(S.flat().flatMap(p=>[ds(p,L),ds(p,R)]))].sort((a,b)=>a-b),e=pal.length-k;
 let ranked=0,position=0,trueCost=0;
 for(let i=0;i<k;i++){ranked+=Math.abs(ds(U[i],L)-ds(V[i],L))+Math.abs(ds(U[i],R)-ds(V[i],R));position+=ds(U[i],V[i]);const [a,b]=S[i];trueCost+=(a[0]+b[0]-D)**2+(a[1]+b[1])**2;
 if(i>0&&(ds(U[i-1],L)>=ds(U[i],L)||ds(U[i-1],R)<=ds(U[i],R)||ds(V[i-1],L)>=ds(V[i],L)||ds(V[i-1],R)<=ds(V[i],R)))throw Error('strict spoke order');}
 if(e<0||trueCost>position||position>ranked||ranked>2*e*D2)throw Error('bound');
 total++; result.rows[k]??={n:0,concentric:0,saturated:0,offcenter:0};const row=result.rows[k];row.n++;if(!e)row.saturated++;if(!trueCost)row.concentric++;else row.offcenter++;
 if(e>0&&(!result.best||trueCost*result.best.den>result.best.num*4*e*D2)) result.best={num:trueCost,den:4*e*D2,centers:S,palette:pal,e};
 }
 if(ids.length===maxDepth)return;
 for(let t=0;t<opts.length;t++){const j=opts[t],ss=new Set(cp[j]);walk([...ids,j],opts.slice(t+1).filter(l=>ss.has(l)));}
 }walk([],segs.map((_,i)=>i));result.stars=String(total);return result;
}
const records=[5,10,13,17].map(D=>checkStars(D,5));
console.log(JSON.stringify(records,null,2));
