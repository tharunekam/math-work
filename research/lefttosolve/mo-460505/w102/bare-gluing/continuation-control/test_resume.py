"""The admissions rules are tested without credentials or branch mutations."""
import importlib.util
from pathlib import Path
import unittest
from unittest.mock import patch
S=importlib.util.spec_from_file_location('resume',Path(__file__).with_name('resume.py'))
m=importlib.util.module_from_spec(S);S.loader.exec_module(m)

class Admission(unittest.TestCase):
    def test_same_lane_is_exclusive(self):
        self.assertTrue(m.run_owns({'path':m.ORIGINAL},'positive'))
        self.assertFalse(m.run_owns({'path':m.SOLO},'positive'))
        self.assertFalse(m.run_owns({'path':m.NEXT,'display_title':'[w102-checkpoint] census 90/1'},'positive'))
        run={'id':99,'path':m.NEXT,'display_title':'[w102-checkpoint] positive 90/1'}
        with patch.object(m,'api',return_value={'workflow_runs':[run]}):
            with self.assertRaisesRegex(RuntimeError,'already reserved'):m.compatible_runs('positive',100)
            m.compatible_runs('positive',98)
    def test_checkpoint_needs_science(self):
        meta={'head_branch':m.BRANCH,'head_repository':{'full_name':m.REPO},'event':'push','status':'completed','run_attempt':1,'path':m.ORIGINAL,'head_sha':'1'*40}
        jobs={'jobs':[{'name':'positive_4 / work','conclusion':'success','id':33}]}
        log=('stdout PUBLISHED GEOMETRY '+'a'*40+' depth 3\nNew censuses 1 frontier exhausted False\n').encode()
        with patch.object(m,'api',side_effect=[meta,jobs]),patch.object(m,'cmd',return_value=log):
            self.assertEqual(m.predecessor('positive',2,1),('1'*40,'a'*40,33))
        with patch.object(m,'api',side_effect=[meta,jobs]),patch.object(m,'cmd',return_value=b'New censuses 0 frontier exhausted False'):
            with self.assertRaisesRegex(RuntimeError,'did not publish'):m.predecessor('positive',2,1)
        with patch.object(m,'api',side_effect=[meta,jobs]),patch.object(m,'cmd',return_value=log.replace(b'False',b'True')):
            with self.assertRaisesRegex(RuntimeError,'completion'):m.predecessor('positive',2,1)
    def test_no_synthetic_resume_after_pause_or_completion(self):
        with patch.object(m,'git',return_value=b'coord'),patch.object(m,'blob_at',return_value={'scope':'W102 bare first-host continuation','pause_roots':list(m.ROOTS)}):
            self.assertIsNone(m.pending('positive','tip',{},None));self.assertIsNone(m.pending('census','tip',{},None))
    def test_unchanged_snapshot_rejected(self):
        need={'lane':'positive','checkpoint_science_sha256':'d'}
        with patch.object(m,'list_files',return_value={'older.json':'a'}),patch.object(m,'blob_at',return_value={'checkpoint_science_sha256':'d'}):
            with self.assertRaisesRegex(RuntimeError,'already requested'):m.check_published(need,'tip')
    def test_census_identifies_exact_remaining_range(self):
        root=211; bare=m.STORE+'/bare-211.json'
        vals={bare:'a',m.STORE+'/host-211/cases-00001-00064.json':'b'}
        drv={'make_base':lambda _: {},'options_after':lambda _p,_h:({}, {8:[(0,0,0,i,i) for i in range(25)]})}
        import tempfile
        with tempfile.TemporaryDirectory() as td,patch.object(m,'git',return_value=b''),patch.object(m,'blob_at',return_value={'status':'UNRESOLVED'}),patch.object(m,'canonical_driver',return_value=drv):
            self.assertEqual(m.pending('census','tip',vals,Path(td)),{'operation':'first_host_interval','sample':root,'orbit':8,'first_case':65,'last_case':100,'signed_orbit_size':100})

if __name__=='__main__':unittest.main()
