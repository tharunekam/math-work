'use strict';
function verifyBlowup(limit=20) {
 const totals={limit,spectra:0,atomAdmissible:0,blowupEntries:0,withoutPureMultiple:0,oneComposite:0,gapOne:0,gapTwo:0};
 function gcd(x,y){while(y){const r=x%y;x=y;y=r;}return x;}
 function trial(s){
  if(s.reduce(gcd)!==1||s[0]===1)return;
  totals.spectra++;
  const a=s[0],N=2*s.at(-1),aw=new Uint8Array(N+1),atoms=[];aw[0]=1;
  for(const x of s)if(!aw[x]){
   atoms.push(x);for(let n=x;n<=N;n++)aw[n]=Math.min(2,aw[n]+aw[n-x]);
  }
  for(let i=0;i<atoms.length;i++)for(let j=0;j<i;j++){
   const n=atoms[i]+atoms[j];if(aw[n]<2&&!s.includes(n))return;
  }
  totals.atomAdmissible++;
  const seeds=atoms.slice(1).filter(t=>aw[a+t]===1).map(t=>t-a);
  if(seeds.length>s.length-atoms.length)throw Error('seed count');
  const reach=new Uint8Array(N+1);reach[0]=1;
  for(const x of [a,...seeds])for(let n=x;n<=N;n++)reach[n]|=reach[n-x];
  for(const x of s){if(!reach[x-a])throw Error('blowup membership');totals.blowupEntries++;}
  if(s.some(x=>x!==a&&x%a===0))return;
  const actual=new Uint8Array(4*a+1);actual[0]=1;
  for(const x of s.slice(1))for(let n=x;n<actual.length;n++)actual[n]|=actual[n-x];
  if(![1,2,3,4].some(j=>actual[j*a]))return;
  totals.withoutPureMultiple++;
  const sums=new Uint8Array(2*a+1);sums[0]=1;
  for(const x of seeds)for(let n=x;n<sums.length;n++)sums[n]|=sums[n-x];
  if(!sums[a]&&!sums[2*a])throw Error('seed sum');
  if(s.length-atoms.length!==1)return;
  totals.oneComposite++;
  const h=atoms.length,delta=atoms[1]-a;
  if(delta===1)totals.gapOne++;else if(delta===2)totals.gapTwo++;else throw Error('atom gap');
  if(a>3*2**(h-2))throw Error('addition chain bound');
  if(delta===2){
   if(a%2!==1||h<3||a>3*2**(h-3))throw Error('odd addition chain');
   if(!atoms.some((x,i)=>i>0&&atoms.slice(i+1).some(y=>x+y===4*a)))throw Error('distinct complementary atoms');
  }
 }
 function choose(p,i){
  if(p.length>=3)trial(p);
  if(p.length===7)return;
  for(let j=i;j<=limit;j++){p.push(j);choose(p,j+1);p.pop();}
 }
 choose([],2);return totals;
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(verifyBlowup(),null,2));
