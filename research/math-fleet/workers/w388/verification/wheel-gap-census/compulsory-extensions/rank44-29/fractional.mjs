function solveFractional(phase,except=29,forced=[3,5,7,11,13,17,19],maxPivot=2200) {
 const width=307,locked=forced.includes(23)?0:23,room=43-forced.length,sites=[],priv=forced.map(()=>[]);
 for(let n=1;n<=width;n++){let lab=forced.filter(p=>(phase+n)%p===0);if(!lab.length)sites.push(n);else if(lab.length===1)priv[forced.indexOf(lab[0])].push(n);}
 if(priv.some(A=>A.length<2))return {kind:'forced-private'};
 const groups=[];for(let p=23;p<width;p+=2){let isPrime=true;for(let d=3;d*d<=p;d+=2)if(p%d===0)isPrime=false;
 if(!isPrime||forced.includes(p)||p===except)continue;let r=Array.from({length:p},()=>[]);
 for(let i=0;i<sites.length;i++)r[sites[i]%p].push(i);
 r=r.filter((v,i)=>v.length>=2&&priv.every(a=>a.filter(n=>n%p!==i).length>=2));
 if(r.length)groups.push({p,r});else if(p===locked)return {kind:'compulsory-23-blocked'};}
 const n=sites.length+groups.length,rows=[];for(let j=0;j<sites.length;j++)rows.push([[j],1]);
 for(let j=0;j<groups.length;j++)for(const members of groups[j].r)rows.push([[...members,-(sites.length+j+1)],groups[j].p===locked?0:1]);
 const m=rows.length,T=Array.from({length:m+1},()=>new Float64Array(n+1)),base=rows.map((_,i)=>n+i),non=Array.from({length:n},(_,i)=>i);
 for(let i=0;i<m;i++){for(const c of rows[i][0])if(c<0)T[i][-c-1]=-1;else T[i][c]=1;T[i][n]=rows[i][1];}
 for(let j=0;j<n;j++)T[m][j]=j<sites.length?-1:1;
 const need=room-(locked?1:0);let pivots=0;
 while(pivots<maxPivot){const O=T[m];let e=-1;for(let j=0;j<n;j++)if(O[j]<-1e-8&&(e<0||O[j]<O[e]-1e-8||(Math.abs(O[j]-O[e])<1e-8&&non[j]<non[e])))e=j;if(e<0)break;
 let l=-1,ratio=Infinity;for(let i=0;i<m;i++)if(T[i][e]>1e-8){const x=T[i][n]/T[i][e];if(x<ratio-1e-9||(Math.abs(x-ratio)<=1e-9&&(l<0||base[i]<base[l]))){l=i;ratio=x;}}
 if(l<0)break;const R=T[l],inv=1/R[e];for(let i=0;i<=m;i++)if(i!==l){const V=T[i],z=V[e];if(Math.abs(z)<1e-13)continue;const c=z*inv;for(let j=0;j<=n;j++)V[j]-=c*R[j];V[e]=-c;}
 for(let j=0;j<=n;j++)R[j]*=inv;R[e]=inv;[base[l],non[e]]=[non[e],base[l]];pivots++;if(O[n]>need+1e-4)break;}
 const D=65536,weights=new Array(sites.length).fill(0);for(let i=0;i<m;i++)if(base[i]<sites.length)weights[base[i]]=Math.max(0,Math.min(D,Math.round(T[i][n]*D)));
 let margin=weights.reduce((a,b)=>a+b,0)-room*D;for(const {p,r}of groups){let cap=0;for(const c of r){let s=0;for(const i of c)s+=weights[i];if(s>cap)cap=s;}margin-=p===locked?cap-D:Math.max(0,cap-D);}
 if(margin<=0)return {kind:'unresolved',margin,pivots,value:T[m][n]};
 return {kind:'weights',scale:D,margin,weights,pivots};
}
for(const s of process.argv.slice(2)){const phase=Number(s);console.log(JSON.stringify({phase,certificate:solveFractional(phase)}));}
