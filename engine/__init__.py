from .store import connect
from .search import Search
from .ingest import Ingest
from .audit import Audit
from .research import Research

class Engine(Search,Ingest,Audit,Research):
    def __init__(self,path,readonly=False,config=None,agent=False):
        self.db=connect(path,readonly)
        self.readonly=readonly
        self.agent_path=path if agent and readonly else None
        self.config=config or {}
    def close(self):
        self.db.close()
