function pair216(sig){
const opt=sig.map(()=>sig.map(()=>[]));for(let i=0;i<sig.length;i++)for(let j=0;j<sig.length;j++){
 let x=sig[i],y=sig[j],ix=+(x.d===5),iy=+(y.d===5);if(!ix&&!iy)continue;
 for(let a=0;a<=1;a++)for(let b=0;b+a<=1;b++){if(!ix&&a!==y.inc[0]||!iy&&b!==x.inc[0])continue;
  const free5=13-ix-iy,xi=x.inc[1]-iy*b,yj=y.inc[1]-ix*a,common3=x.inc[0]*y.inc[0];if(xi<0||yj<0)continue;
  for(let m=Math.max(0,xi+yj-free5);m<=Math.min(xi,yj);m++){
    const D=[...Array(m).fill(3),...Array(xi+yj-2*m).fill(4),...Array(free5-xi-yj+m).fill(5)];
    if(ix&&iy)D.push(3-x.inc[0]-y.inc[0]);D.sort((u,v)=>u-v);
    for(let h=0;h<=Math.min(x.h,y.h);h++){
      const c=12-(x.d-1)*a-(y.d-1)*b-common3-m-h,e=216-x.p-y.p+c,H=15-x.h-y.h+h,A=42+x.b+y.b+a+b,F=e-H;
      if(c<0||H<0||e<0||e>136||!validSmall(12,e,H,A,D))continue;
      const topx=x.p-x.h===42,topy=y.p-y.h===42;
      if((topx||topy)&&(F>123||F===123&&e>132))continue;
      if((topx&&x.p===47||topy&&y.p===47)&&e>132)continue;
      if(e===134&&H<10||e===135&&H<12||e===136&&H<12)continue;
      opt[i][j].push({a,b,m,h,c,e,H});
    }
  }
 }
}return opt;}
function profiles216(S,opt){
 const all=S.map((x,i)=>i).filter(i=>S[i].d===3),low=S.map((x,i)=>i).filter(i=>S[i].d===5),out={};
 for(const root of all){const x=S[root],ids=low.filter(i=>opt[root][i].length);
 const t=ids.map(i=>[S[i].inc[0],S[i].inc[1],(S[i].p-S[i].h-42)/2]);
 const min=[],max=[];for(let j=ids.length-1;j>=0;j--){min[j]=t[j].map((v,k)=>Math.min(v,min[j+1]?.[k]??v));max[j]=t[j].map((v,k)=>Math.max(v,max[j+1]?.[k]??v));}
 const rows=[],part=[];
 function rec(j,left,r){
  if(!left){if(r.every(v=>!v))rows.push([root,...part]);return;}if(j>=ids.length||r.some((v,k)=>v<left*min[j][k]||v>left*max[j][k]))return;
  const v=t[j];let lim=left;for(let k=0;k<3;k++)if(v[k])lim=Math.min(lim,Math.floor(r[k]/v[k]));let q=r.slice();for(let a=0;a<=lim;a++){if(a){part.push(ids[j]);q=q.map((b,k)=>b-v[k]);}rec(j+1,left-a,q);}part.length-=lim;
 }
 rec(0,13,[3,65-x.inc[1],7-(x.p-x.h-43)/2]);out[root]=rows;
 }return out;}
