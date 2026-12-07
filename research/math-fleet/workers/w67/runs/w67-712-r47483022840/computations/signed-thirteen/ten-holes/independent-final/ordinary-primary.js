function ordinaryTransport(S){
 const n=13,FULL=8191,pc=Array(8192).fill(0);for(let i=1;i<8192;i++)pc[i]=1+pc[i&(i-1)];const V=Array.from({length:13},(_,i)=>i),H=Array.from({length:10},(_,k)=>V.reduce((t,i)=>t|((S[i]>>k&1)<<i),0));
 const q=(i,j)=>i<2&&j<2?-1:i<2||j<2?7:6,D=V.map(i=>37+(i<2?1:0)+pc[S[i]]),c=(i,j)=>q(i,j)+pc[S[i]&S[j]];
 const tris=[],ids=new Int16Array(8192).fill(-1),ht=new Uint8Array(8192),C=new Int16Array(8192),cap=new Int16Array(8192);
 function bound(k,h){switch(k){case 0:case 1:case 2:return 0;case 3:return h?0:1;case 4:return 3;case 5:return 7;case 6:return 14;case 7:return h?23:22;case 8:return Math.min(36,34+h);case 9:return Math.min(54,48+2*h);case 10:return [66,68,70,72,74,73,75][Math.min(6,h)];case 11:return [89,92,94,96,98,100,100,101,101,102][Math.min(9,h)];case 12:return [120,122,123,126,127,128,130,131,132,132,134,134,136][Math.min(12,h)];case 13:return 171;}}
 for(let m=0;m<8192;m++){let z=171;for(const i of V)if(m>>i&1){z-=D[i];for(let j=0;j<i;j++)if(m>>j&1)z+=c(i,j);}C[m]=z;ht[m]=H.filter(h=>(h&m)===h).length;cap[m]=bound(pc[m],ht[m]);if(pc[m]===3){ids[m]=tris.length;tris.push(m);}}
 const rows=[],lo=new Int8Array(286),hi=new Int8Array(286).fill(1);
 function indices(m){const L=[];for(let z=m;z;z=(z-1)&m)if(ids[z]>=0)L.push(ids[z]);return L;}
 for(let m=0;m<=FULL;m++){const k=pc[m];if(k<3||k>9)continue;const low=Math.max(0,C[m]-cap[FULL^m]),upp=cap[m];if(low>upp)return {kind:"cut",m,low,upp};
 if(k===3){lo[ids[m]]=low;hi[ids[m]]=upp;continue;}if(low>0||upp<k*(k-1)*(k-2)/6)rows.push({lower:low,upper:upp,L:indices(m),m});}
 const fs=[66,67,68,69,70,68,69,68,67,66,65];
 for(let j=0;j<tris.length;j++){const t=tris[j],vs=V.filter(i=>t>>i&1),[i,k,l]=vs, Q=q(i,k)+q(i,l)+q(k,l),ordSum=c(i,k)+c(i,l)+c(k,l);
 const states=(H.includes(t)?[-1]:[0,1]).filter(w=>161-vs.reduce((a,v)=>a+37+(v<2?1:0),0)+Q-w<=fs[ht[FULL^t]]&&(w!==1||ordSum<=23));if(!states.length)return {kind:"triple",t};lo[j]=Math.max(lo[j],+(states.length===1&&states[0]===1));hi[j]=Math.min(hi[j],+states.includes(1));if(lo[j]>hi[j])return {kind:'conflicting triple bounds',t};}
 for(let i=0;i<13;i++){const L=tris.flatMap((t,j)=>(t>>i&1)?[j]:[]);rows.push({lower:D[i],upper:D[i],L,m:1<<i});for(let j=0;j<i;j++){const m=(1<<i)|(1<<j),L=tris.flatMap((t,k)=>(t&m)===m?[k]:[]);rows.push({lower:c(i,j),upper:c(i,j),L,m});}}
 let round=0,changed=true;while(changed){round++;changed=false;for(const r of rows){let low=0,upp=0;for(const j of r.L){low+=lo[j];upp+=hi[j];}if(low>r.upper||upp<r.lower)return {kind:"propagation",round,m:r.m,low,upp,required:[r.lower,r.upper]};if(low===r.upper||upp===r.lower){for(const j of r.L)if(lo[j]!==hi[j]){if(low===r.upper)hi[j]=lo[j];else lo[j]=hi[j];changed=true;}}}}
 return {kind:"remaining",fixed:lo.reduce((a,v,i)=>a+(v===hi[i]),0)};
}
module.exports={ordinaryTransport};
