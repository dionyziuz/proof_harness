"""FastAPI REST + SSE backend for the self-hostable Proof-Harness Web UI."""

from web_api.server import app, create_app

__all__ = ["app", "create_app"]
