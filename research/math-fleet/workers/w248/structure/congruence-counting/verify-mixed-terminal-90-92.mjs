import { integralSignedWordCounts } from '../../geometry/signed-integral-word-counts.mjs';
import checks from './verify-mixed-terminal-90-92.cjs';
const args=process.argv.slice(2),levels=args.filter(x=>x!=='--replay').map(Number);
for(const m of levels.length?levels:[90,92])console.log(JSON.stringify(checks.verify(m,integralSignedWordCounts,args.includes('--replay'))));
