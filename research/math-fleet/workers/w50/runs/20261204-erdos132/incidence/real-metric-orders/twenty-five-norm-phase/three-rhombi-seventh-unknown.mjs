// Near the unique nonmedian collision q0 = ±1/5, six known squares remain.
// Scale every physical square by 25, so short=100, diameter=300.
const H=[16,36,76,156,196,256],P=H.map(x=>[x,0]).concat([[0,1]]),N=100,D=300;
const Q=(x,y)=>x*x+x*y+y*y,add=(a,b,s=1)=>a.map((x,i)=>x+s*b[i]),mul=(a,s)=>a.map(x=>s*x),sq=([a,b],[c,d])=>[Q(a,c),2*a*b+a*d+b*c+2*c*d,Q(b,d)];
const gcd=(x,y)=>y?gcd(y,x%y):Math.abs(x),can=a=>{const g=a.reduce((k,x)=>gcd(k,x),0)*(a.find(x=>x)<0?-1:1);return g?a.map(x=>x/g):a;};
function roots(F){const [c,b,a]=can(F);if(!a)return b?[can([c,b,0])]:[];const d=b*b-4*a*c;if(!Number.isSafeInteger(d))throw Error('overflow');if(d<0)return [];const z=Math.floor(Math.sqrt(d));if(z*z!==d)return [can([c,b,a])];return [...new Map([can([b+z,2*a,0]),can([b-z,2*a,0])].map(k=>[k.join(),k])).values()];}
function zero([c,b,a],[C,B,A]){if(A)return c*A===a*C&&b*A===a*B;const v=c*B*B-b*B*C+a*C*C;if(!Number.isSafeInteger(v))throw Error('overflow');return v===0;}
function interval([c,b,a]){if(!a){if(b<0){b=-b;c=-c;}return -c>0&&-c<=300*b;}if(a<0){c=-c;b=-b;a=-a;}const end=c+300*b+90000*a;
 return c===0||end===0||(c<0)!==(end<0)||c>0&&end>0&&b<=0&&-b<=600*a&&b*b>=4*a*c;}
function pins(){const all=[],exception=new Map();for(let i=0;i<7;i++)for(let j=0;j<7;j++)for(let k=0;k<7;k++){const a=P[i],b=P[j],c=P[k],u=add(add(a,[N,0]),b,-1),v=add(add(a,[N,0]),c,-1);
 const X=add(mul(u,2),v,-1),Y=add(mul(v,2),u,-1),E=add(sq(X,Y),mul([...a,0],900),-1);
 all.push({X,Y,lab:[i,j,k],fourth:add(add(add(b,c),a,-1),[N,0]),E});if([i,j,k].includes(6)){if(!E.some(Boolean))throw Error('free new radius');for(const f of roots(E))exception.set(f.join(),f);}}
 return {all,exceptions:[...exception.values()]};}
function check(G,f,mark){const pts=[];
 for(const z of G){if(!zero(z.E,f))continue;const labels=z.lab.slice();if(mark==='R'){const j=P.findIndex(u=>zero([...add(z.fourth,u,-1),0],f));if(j<0)continue;labels.push(j);}pts.push({...z,labels});}
 const edges=pts.map(a=>pts.map(b=>{const e=sq(add(a.X,b.X,-1),add(a.Y,b.Y,-1));return [N,D].find(d=>zero(add(e,[900*d,0,0],-1),f))||0;}));
 const result={},S=[];function visit(I,s,d){const t=S.length,k=t===1?'1':t===2&&s===1?'S':t===3&&s===3?'T':t===3&&s===2&&d===1?'V':t===4&&s===5&&d===1?'R':null;
 if(k){let e=0;for(const i of S)for(const lab of pts[i].labels)e+=Number(lab===6);result[mark+k]=Math.max(result[mark+k]||0,e);}
 if(t===4)return;for(let j=0;j<I.length;j++){const x=I[j],ss=S.filter(y=>edges[x][y]===N).length,dd=S.filter(y=>edges[x][y]===D).length;S.push(x);visit(I.slice(j+1).filter(y=>edges[x][y]),s+ss,d+dd);S.pop();}}
 visit(pts.map((_,i)=>i),0,0);return result;}
const {all,exceptions}=pins(),result=[];for(const f of exceptions){if(!interval(f)||H.some(x=>zero([-x,1,0],f)))continue;
 const maxima={...check(all,f,'T'),...check(all,f,'R')};
 for(const [tag,v] of Object.entries(maxima))if(!tag.endsWith('1')&&(tag!=='TS'&&v||tag==='TS'&&v>2))throw Error('additional colour occurs on a forbidden type');
 result.push({f,maxima});}
if(exceptions.length!==24||result.length!==14)throw Error('unknown seventh coverage');
console.log(JSON.stringify({excandidates:exceptions.length,result},null,2));
