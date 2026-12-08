function replay(){
  const check=(b,msg)=>{if(!b)throw Error(msg)};
  function* comps(n,q,p=[]){if(q===1){yield [...p,n];return}for(let a=0;a<=n;a++)yield* comps(n-a,q-1,[...p,a])}
  function missing(e,m){const q=e.length;for(let j=0;j<q;j++){let s=0,ok=true;for(let h=0;h<m;h++){s+=e[(j+h)%q];if(s<h+2){ok=false;break}}if(ok)return true}return false}
  function edit(e,m,J){const q=e.length;for(let j=0;j<q;j++){if(e[j]===m){for(let d=1;d<=m-2;d++)if(e[(j+d)%q]===1)return false;if(J[j]&&e[(j+m-1)%q]===1)return false;if(e[(j+m)%q]===1)return true}if(J[j]&&e[j]===m-1&&e[(j+m-1)%q]===2)return true}return missing(e,m)}
  let occupancies=0,obstructions=0,bonusCases=0,patternChecks=0,wordChecks=0;const parameters=[];
  for(let m=4;m<=6;m++)for(let q=m+1;q<=m+3;q++){
    const masks=[Array(q).fill(true),Array(q).fill(false),Array.from({length:q},(_,j)=>j%2===0),Array.from({length:q},(_,j)=>j===0)];
    const oldEdges=[...comps(m+1,q)];
    for(let j=0;j<q;j++){const e=Array(q).fill(0);e[j]=m-1;e[(j+m-1)%q]=2;check(!missing(e,m),"deleted pair was missing");patternChecks++;const f=Array(q).fill(0);f[j]=m;f[(j+m-1)%q]=1;check(missing(f,m),"added edge not missing");patternChecks++}
    for(const c of comps(q+1,q)){occupancies++;
      let j=-1;for(let a=0;a<q;a++){let s=0,ok=true;for(let h=0;h<q;h++){s+=c[(a+h)%q]-1;if(s<=0){ok=false;break}}if(ok){j=a;break}}check(j>=0,"no cut");
      const e=Array(q).fill(0);let left=m+1;for(let h=0;h<m;h++){let b=(j+h)%q;e[b]=Math.min(c[b],left);left-=e[b]}check(left===0&&missing(e,m),"greedy not missing");
      for(const J of masks){let f=e.slice();if(!edit(f,m,J)){
          check(e[j]===m,"not heavy");const d=Array.from({length:m-1},(_,i)=>i+1).find(d=>e[(j+d)%q]===1);check(d!==undefined,"no singleton");let extra=-1;for(let h=0;h<m;h++){let b=(j+h)%q;if(c[b]>e[b]){extra=b;break}}
          if(extra===j){f[j]++ ;f[(j+d)%q]--}
          else if(extra>=0){f[j]--;f[extra]++;if(d===m-1&&extra===(j+m-1)%q)bonusCases++}
          else{f[(j+d)%q]--;f[(j+m)%q]++}
        }
        check(f.every((x,i)=>x>=0&&x<=c[i])&&f.reduce((a,b)=>a+b,0)===m+1&&edit(f,m,J),"failed witness");obstructions++;
      }
    }
    parameters.push([q+1,m+1]); 
  }
  function fact(n){let p=1n;for(let i=2;i<=n;i++)p*=BigInt(i);return p}
  for(const q of [6,8,10]){const m=4,N=Array.from({length:q},(_,i)=>BigInt(i%2===0?5:1));let F=0n;for(const e of comps(5,q)){wordChecks++;if(edit(e,m,N.map((_,j)=>j%2===0))){let w=fact(5);for(let i=0;i<q;i++)w=w*N[i]**BigInt(e[i])/fact(e[i]); // multinomial division may truncate if successive divisors? all factorial product divides 120, so exact
    F+=w}}
    check(F*162n===39797n*BigInt(q)*3n**5n,"weighted word identity");}
  return {parameters,occupancies,obstructions,bonusCases,patternChecks,wordChecks,rank5_missing_coefficient:"39797/162",root_status:"IN_PROGRESS"};
}
console.log(JSON.stringify(replay(),null,2));
