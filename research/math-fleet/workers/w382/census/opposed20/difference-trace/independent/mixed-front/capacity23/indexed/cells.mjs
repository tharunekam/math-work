import {lines23} from '../policy.mjs';
export function fastCellAudit(cap,small,policyBytes){
 const row=lines23(),rmap=new Uint8Array(cap.length),nibbles=new Uint8Array(cap.length/2);let at=0,prior=0;
 while(at<policyBytes.length){let z=0,m=1;for(;;){const b=policyBytes[at++];z+=(b&127)*m;if(b<128)break;m*=128;}prior+=z;rmap[prior]=policyBytes[at++];}
 const partHist=Array(21).fill(0),byValue=Array(16).fill(0),tests=Array(21).fill(0);let rowChecks=0;
 function partitionTest(x,t){
  for(let i=3;i<=20;i++){tests[i-3]++;if(small[x&((1<<i)-1)]+small[x>>>i]<=t)return i-3;}
  tests[18]++;if(small[x&1]+small[(x>>>1)&1048575]+small[x>>>21]<=t)return 18;
  tests[19]++;if(small[x&3]+small[(x>>>2)&1048575]+small[x>>>22]<=t)return 19;
  tests[20]++;if(small[x&3]+small[(x>>>2)&524287]+small[x>>>21]<=t)return 20;
  throw Error('missing capacity endpoint');
 }
 for(let x=0;x<cap.length;x++){const c=cap[x];if(c>15)throw Error('word width');nibbles[x>>>1]|=c<<((x&1)*4);byValue[c]++;
  if(!rmap[x]){partHist[partitionTest(x,c)]++;continue;}rowChecks++;
  const r=row[rmap[x]-1];if((r[0]&x)!==r[0])throw Error('non-removable');for(let i=1;i<5;i++)if(cap[x^r[i]]>c||x<=(x^r[i]))throw Error('unsound decrease');
 }
 return {nibbles,report:{words:cap.length,row_checks:rowChecks,partition_checks:cap.length-rowChecks,partition_tests:tests.reduce((a,b)=>a+b,0),partition_outcomes:partHist,by_value:byValue}};
}