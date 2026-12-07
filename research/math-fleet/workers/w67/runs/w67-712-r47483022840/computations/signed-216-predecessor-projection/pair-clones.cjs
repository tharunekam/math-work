function pairClone216(S,O,grade){
 const grades=grade.grade14.filter(o=>!o.z.cut).map(o=>o.R),out=O.map(a=>a.map(b=>[]));
 function chk(x,y,q){const keep=[3,5],ds=[3,5],counts=[1,13],xx=[0,1],yy=[0,1],c3=x.inc[0]*y.inc[0],cm=[c3,q.m];let kinds=[];
  for(let k=0;k<2;k++){const N=counts[k]-+(x.d===ds[k])-+(y.d===ds[k]),X=x.inc[k]-(y.d===ds[k]?q.b:0),Y=y.inc[k]-(x.d===ds[k]?q.a:0);const nums=[N-X-Y+cm[k],X-cm[k],Y-cm[k],cm[k]];if(nums.some(v=>v<0))return false;for(let g=0;g<4;g++)if(nums[g])kinds.push([ds[k],g,nums[g]]);}
 const p=y.p-q.c,h=y.h-q.h,d=y.d-q.b,b=y.b-(1-q.a-q.b);
 if(p<0||h<0||b<0||d<0)return false;
 for(let t=1;t<=6;t++){let n=13+t,k=t*(t+1)/2,j=t*(t+1)*(t-1)/6,E=216-x.p+t*p+k*d,H=15-x.h+t*h+k*b+j,F=E-H,A=68-13+x.b+t*(12-b);
  if(E>[0,220,275,335,405,486,574][t]||F>[0,201,251,308,372,446,528][t])return false;
  const as=Array(t+1).fill(d);for(let [deg,g,num]of kinds)for(let z=0;z<num;z++)as.push(deg-(g&1)+(g>>1)*t);as.sort((u,v)=>u-v);
  if(!validSmall(n,E,H,A,as))return false;
  if(t===1&&F===201&&!grades.some(r=>r.E===E&&r.A===A&&r.ds.join()===as.join()))return false;
  if(t===2&&F===251&&(E!==270||A!==78||as.join()!=='4,5,5,5,5,5,5,5,5,5,5,6,6,6,6'))return false;
 }
 return true;
 }
 for(let i=0;i<S.length;i++)for(let j=0;j<S.length;j++)for(const s of O[i][j])if(chk(S[i],S[j],s)&&chk(S[j],S[i],{...s,a:s.b,b:s.a}))out[i][j].push(s);return out;
}
